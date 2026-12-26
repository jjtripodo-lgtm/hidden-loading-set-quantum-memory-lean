module
public import Matching.Defs

public section

open Matrix
open scoped ComplexOrder

namespace Matching

private def parity {ι : Type} [DecidableEq ι] (l : List ι) : ι → ZMod 2 :=
  fun i => (l.count i : ZMod 2)

private def Wspan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (p : ι → ZMod 2) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ {x | ∃ l : List ι, parity l = p ∧ x = (l.map A).prod}

private def zmodSign (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma fun_zmod2_add_self {ι : Type} (p : ι → ZMod 2) : p + p = 0 :=
  funext fun i => zmod2_add_self (p i)

private lemma zmodSign_zero : zmodSign 0 = 1 := by
  simp [zmodSign]

private lemma zmodSign_one : zmodSign 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSign, h]

private lemma zmodSign_add (a b : ZMod 2) : zmodSign (a + b) = zmodSign a * zmodSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_zero, zmodSign_one]
  · simp [zmodSign_zero, zmodSign_one]
  · rw [zmod2_add_self, zmodSign_zero, zmodSign_one]
    norm_num

private lemma zmodSign_inj {a b : ZMod 2} (h : zmodSign a = zmodSign b) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · exfalso
    rw [zmodSign_zero, zmodSign_one] at h
    norm_num at h
  · exfalso
    rw [zmodSign_zero, zmodSign_one] at h
    norm_num at h
  · rfl

private lemma parity_nil {ι : Type} [DecidableEq ι] : parity ([] : List ι) = 0 := by
  funext i
  simp [parity]

private lemma parity_append {ι : Type} [DecidableEq ι] (l₁ l₂ : List ι) :
    parity (l₁ ++ l₂) = parity l₁ + parity l₂ := by
  funext i
  simp [parity, List.count_append]

private lemma parity_reverse {ι : Type} [DecidableEq ι] (l : List ι) :
    parity l.reverse = parity l := by
  funext i
  simp [parity, List.count_reverse]

private lemma wspan_zero_eq_evenSpan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) : Wspan A 0 = evenSpan A := by
  unfold Wspan evenSpan
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, fun i => ?_, rfl⟩
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    exact congrFun hl i
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, funext fun i => ?_, rfl⟩
    rw [parity, Pi.zero_apply, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    exact hl i

private lemma one_mem_wspan_zero {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) : (1 : Matrix n n ℂ) ∈ Wspan A 0 :=
  Submodule.subset_span ⟨[], parity_nil, by simp⟩

private lemma mul_mem_wspan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℂ} {p q : ι → ZMod 2} {x y : Matrix n n ℂ}
    (hx : x ∈ Wspan A p) (hy : y ∈ Wspan A q) : x * y ∈ Wspan A (p + q) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨l₁, hl₁, rfl⟩
    induction hy using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨l₂, hl₂, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [parity_append, hl₁, hl₂]
      · simp [List.map_append, List.prod_append]
    | zero =>
      simp
    | add b₁ b₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c b _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero =>
    simp
  | add a₁ a₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c a _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

private lemma conjTranspose_list_prod_herm {ι n : Type} [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) (l : List ι) :
    ((l.map A).prod)ᴴ = (l.reverse.map A).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.reverse_cons, List.map_append, List.prod_append, Matrix.conjTranspose_mul, ih,
      (hA a).eq]

private lemma conjTranspose_mem_wspan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) {p : ι → ZMod 2} {x : Matrix n n ℂ}
    (hx : x ∈ Wspan A p) : xᴴ ∈ Wspan A p := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨l.reverse, ?_, ?_⟩
    · rw [parity_reverse, hl]
    · exact conjTranspose_list_prod_herm hA l
  | zero =>
    simp
  | add a₁ a₂ _ _ ih₁ ih₂ =>
    rw [Matrix.conjTranspose_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c a _ ih =>
    rw [Matrix.conjTranspose_smul]
    exact Submodule.smul_mem _ (star c) ih

private lemma trace_conjTranspose_mul_self_eq_ofReal {n : Type} [Fintype n] (M : Matrix n n ℂ) :
    (Mᴴ * M).trace = ((∑ i : n, ∑ j : n, Complex.normSq (M j i) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

private lemma sum_normSq_pos {n : Type} [Fintype n] {M : Matrix n n ℂ} (hM : M ≠ 0) :
    0 < ∑ i : n, ∑ j : n, Complex.normSq (M j i) := by
  have hex : ∃ j i, M j i ≠ 0 := by
    by_contra h
    push Not at h
    apply hM
    ext j i
    exact h j i
  rcases hex with ⟨j₀, i₀, h₀⟩
  have hinner : 0 < ∑ j : n, Complex.normSq (M j i₀) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ _, Complex.normSq_pos.mpr h₀⟩
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ _, hinner⟩

private lemma smul_left_cancel_mat {n : Type} {c₁ c₂ : ℂ} {M : Matrix n n ℂ}
    (hM : M ≠ 0) (h : c₁ • M = c₂ • M) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • M = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hM)

private theorem q3_partA
    (hT3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 →
      ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
        ∀ x ∈ evenSpan A, ∃ z : ℂ, e * x * e = z • e)
    {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (f : Matrix n n ℂ) (hf : f ≠ 0) :
    ∃ (e : Matrix n n ℂ)
      (P : Submodule (ZMod 2) (ι → ZMod 2))
      (t : P → Matrix n n ℂ)
      (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2),
      e ∈ Wspan A 0 ∧ e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
      (∀ p : ι → ZMod 2, p ∉ P → ∀ x ∈ Wspan A p, e * x * e = 0) ∧
      (∀ p : P, t p ∈ Wspan A p.1 ∧ e * t p = t p ∧ t p * e = t p ∧
        (t p).IsHermitian ∧ t p * t p = e) ∧
      (∀ p : P, ω p p = 0) ∧
      (∀ p q : P, t p * t q = zmodSign (ω p q) • (t q * t p)) := by
  classical
  obtain ⟨e, he_even, he_herm, he_idem, hfe_ne, hscalar_even⟩ := hT3 A hA hA2 f hf
  have he_mem : e ∈ Wspan A 0 := by rwa [wspan_zero_eq_evenSpan]
  have hscalar : ∀ x ∈ Wspan A 0, ∃ z : ℂ, e * x * e = z • e := by
    intro x hx
    exact hscalar_even x (by rwa [← wspan_zero_eq_evenSpan])
  have he_ne : e ≠ 0 := by
    intro h0
    apply hfe_ne
    rw [h0, mul_zero]
  let Pset : Set (ι → ZMod 2) := {p | ∃ x ∈ Wspan A p, e * x * e ≠ 0}
  have hex_t : ∀ p : ι → ZMod 2, p ∈ Pset →
      ∃ tp : Matrix n n ℂ,
        tp ∈ Wspan A p ∧ e * tp = tp ∧ tp * e = tp ∧ tp.IsHermitian ∧ tp * tp = e := by
    intro p ⟨w, hw_mem, hx_ne⟩
    let x : Matrix n n ℂ := e * w * e
    have hx_mem : x ∈ Wspan A p := by
      have h1 : e * w ∈ Wspan A (0 + p) := mul_mem_wspan he_mem hw_mem
      rw [zero_add] at h1
      have h2 : (e * w) * e ∈ Wspan A (p + 0) := mul_mem_wspan h1 he_mem
      simpa only [x, add_zero] using h2
    have hxh_mem : xᴴ ∈ Wspan A p := conjTranspose_mem_wspan hA hx_mem
    have hex : e * x = x := by
      simp only [x, ← Matrix.mul_assoc, he_idem]
    have hxe : x * e = x := by
      simp only [x, Matrix.mul_assoc, he_idem]
    have hexh : e * xᴴ = xᴴ := by
      have := congrArg Matrix.conjTranspose hxe
      simpa only [Matrix.conjTranspose_mul, he_herm.eq] using this
    have hxhe : xᴴ * e = xᴴ := by
      have := congrArg Matrix.conjTranspose hex
      simpa only [Matrix.conjTranspose_mul, he_herm.eq] using this
    let h₁ : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (x + xᴴ)
    let h₂ : Matrix n n ℂ := (-(Complex.I / 2)) • (x - xᴴ)
    have hh_decomp : h₁ + Complex.I • h₂ = x := by
      ext i j
      simp only [h₁, h₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
    have hex_h : ∃ h : Matrix n n ℂ,
        h ∈ Wspan A p ∧ e * h = h ∧ h * e = h ∧ h.IsHermitian ∧ h ≠ 0 := by
      by_cases hh₁ : h₁ = 0
      · have hh₂ : h₂ ≠ 0 := by
          intro hh₂
          apply hx_ne
          change x = 0
          rw [← hh_decomp, hh₁, hh₂]
          simp
        refine ⟨h₂, ?_, ?_, ?_, ?_, hh₂⟩
        · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hx_mem hxh_mem)
        · simp only [h₂, mul_smul_comm, mul_sub, hex, hexh]
        · simp only [h₂, smul_mul_assoc, sub_mul, hxe, hxhe]
        · rw [Matrix.IsHermitian]
          ext i j
          simp only [h₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
            smul_eq_mul, Complex.star_def, map_mul, map_neg, map_div₀, map_ofNat, map_sub,
            Complex.conj_I, Complex.conj_conj]
          ring
      · refine ⟨h₁, ?_, ?_, ?_, ?_, hh₁⟩
        · exact Submodule.smul_mem _ _ (Submodule.add_mem _ hx_mem hxh_mem)
        · simp only [h₁, mul_smul_comm, mul_add, hex, hexh]
        · simp only [h₁, smul_mul_assoc, add_mul, hxe, hxhe]
        · rw [Matrix.IsHermitian]
          ext i j
          simp only [h₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
            smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_ofNat, map_add,
            Complex.conj_conj]
          ring
    obtain ⟨h, hh_mem, heh, hhe, hh_herm, hh_ne⟩ := hex_h
    have hhh_mem : h * h ∈ Wspan A 0 := by
      have := mul_mem_wspan hh_mem hh_mem
      rwa [fun_zmod2_add_self] at this
    obtain ⟨z, hz⟩ := hscalar (h * h) hhh_mem
    have hhh_eq : h * h = z • e := by
      have hleft : e * (h * h) * e = h * h := by
        calc
          e * (h * h) * e = (e * h) * (h * e) := by simp only [Matrix.mul_assoc]
          _ = h * h := by rw [heh, hhe]
      rwa [hleft] at hz
    let rh : ℝ := ∑ i : n, ∑ j : n, Complex.normSq (h j i)
    let re : ℝ := ∑ i : n, ∑ j : n, Complex.normSq (e j i)
    have hrh_pos : 0 < rh := sum_normSq_pos hh_ne
    have hre_pos : 0 < re := sum_normSq_pos he_ne
    have htr : (rh : ℂ) = z * (re : ℂ) := by
      have h1 : (h * h).trace = (rh : ℂ) := by
        have hh_mul : h * h = hᴴ * h := by rw [hh_herm.eq]
        rw [hh_mul]
        exact trace_conjTranspose_mul_self_eq_ofReal h
      have h2 : e.trace = (re : ℂ) := by
        have he_mul : e * e = eᴴ * e := by rw [he_herm.eq]
        calc
          e.trace = (e * e).trace := by rw [he_idem]
          _ = (eᴴ * e).trace := by rw [he_mul]
          _ = (re : ℂ) := trace_conjTranspose_mul_self_eq_ofReal e
      calc
        (rh : ℂ) = (h * h).trace := h1.symm
        _ = (z • e).trace := by rw [hhh_eq]
        _ = z * e.trace := by simp [Matrix.trace_smul]
        _ = z * (re : ℂ) := by rw [h2]
    let r : ℝ := rh / re
    have hr_pos : 0 < r := div_pos hrh_pos hre_pos
    have hz_eq : z = (r : ℂ) := by
      have hre_ne : (re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre_pos.ne'
      simp only [r, Complex.ofReal_div]
      exact (eq_div_iff hre_ne).mpr htr.symm
    let s : ℝ := (Real.sqrt r)⁻¹
    refine ⟨(s : ℂ) • h, ?_, ?_, ?_, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ hh_mem
    · rw [mul_smul_comm, heh]
    · rw [smul_mul_assoc, hhe]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hh_herm.eq]
    · have hs2 : s * s * r = 1 := by
        have hsq_mul : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
        simp only [s]
        rw [← mul_inv, hsq_mul, inv_mul_cancel₀ hr_pos.ne']
      calc
        ((s : ℂ) • h) * ((s : ℂ) • h) = (s : ℂ) • ((s : ℂ) • (h * h)) := by
          rw [smul_mul_assoc, mul_smul_comm]
        _ = ((s * s : ℝ) : ℂ) • ((r : ℂ) • e) := by
          rw [smul_smul, hhh_eq, hz_eq, Complex.ofReal_mul]
        _ = ((s * s * r : ℝ) : ℂ) • e := by
          rw [smul_smul, ← Complex.ofReal_mul]
        _ = e := by rw [hs2, Complex.ofReal_one, one_smul]
  let P : Submodule (ZMod 2) (ι → ZMod 2) := {
    carrier := Pset
    zero_mem' := ⟨1, one_mem_wspan_zero A, by rw [mul_one, he_idem]; exact he_ne⟩
    add_mem' := by
      intro p q hp hq
      obtain ⟨tp, htp_mem, hetp, htpe, _, htp2⟩ := hex_t p hp
      obtain ⟨tq, htq_mem, hetq, htqe, _, htq2⟩ := hex_t q hq
      refine ⟨tp * tq, mul_mem_wspan htp_mem htq_mem, ?_⟩
      have hfix : e * (tp * tq) * e = tp * tq := by
        calc
          e * (tp * tq) * e = (e * tp) * (tq * e) := by simp only [Matrix.mul_assoc]
          _ = tp * tq := by rw [hetp, htqe]
      rw [hfix]
      intro hzero
      apply he_ne
      calc
        e = tp * tp := htp2.symm
        _ = tp * e * tp := by rw [htpe]
        _ = tp * (tq * tq) * tp := by rw [htq2]
        _ = (tp * tq) * (tq * tp) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero, zero_mul]
    smul_mem' := by
      intro c p hp
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp only [zero_smul]
        exact ⟨1, one_mem_wspan_zero A, by rw [mul_one, he_idem]; exact he_ne⟩
      · simpa only [one_smul] using hp
  }
  let t : P → Matrix n n ℂ := fun p => Classical.choose (hex_t p.1 p.2)
  have ht_spec : ∀ p : P,
      t p ∈ Wspan A p.1 ∧ e * t p = t p ∧ t p * e = t p ∧ (t p).IsHermitian ∧ t p * t p = e :=
    fun p => Classical.choose_spec (hex_t p.1 p.2)
  have ht_mul_ne : ∀ p q : P, t p * t q ≠ 0 := by
    intro p q hzero
    obtain ⟨_, _, htpe, _, htp2⟩ := ht_spec p
    obtain ⟨_, _, _, _, htq2⟩ := ht_spec q
    apply he_ne
    calc
      e = t p * t p := htp2.symm
      _ = t p * e * t p := by rw [htpe]
      _ = t p * (t q * t q) * t p := by rw [htq2]
      _ = (t p * t q) * (t q * t p) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, zero_mul]
  have ht_triple_ne : ∀ p q r : P, t p * (t q * t r) ≠ 0 := by
    intro p q r hzero
    obtain ⟨_, hetq, _, _, _⟩ := ht_spec q
    obtain ⟨_, _, _, _, htp2⟩ := ht_spec p
    apply ht_mul_ne q r
    calc
      t q * t r = (e * t q) * t r := by rw [hetq]
      _ = e * (t q * t r) := by simp only [Matrix.mul_assoc]
      _ = (t p * t p) * (t q * t r) := by rw [htp2]
      _ = t p * (t p * (t q * t r)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, mul_zero]
  have h1dim : ∀ (p : P) (y : Matrix n n ℂ), y ∈ Wspan A p.1 → ∃ c : ℂ, e * y * e = c • t p := by
    intro p y hy
    obtain ⟨htp_mem, hetp, htpe, _, htp2⟩ := ht_spec p
    have hprod_mem : (e * y * e) * t p ∈ Wspan A 0 := by
      have h1 : e * y ∈ Wspan A (0 + p.1) := mul_mem_wspan he_mem hy
      rw [zero_add] at h1
      have h2 : e * y * e ∈ Wspan A (p.1 + 0) := mul_mem_wspan h1 he_mem
      rw [add_zero] at h2
      have h3 : (e * y * e) * t p ∈ Wspan A (p.1 + p.1) := mul_mem_wspan h2 htp_mem
      rwa [fun_zmod2_add_self] at h3
    obtain ⟨c, hc⟩ := hscalar ((e * y * e) * t p) hprod_mem
    have hfix : e * ((e * y * e) * t p) * e = (e * y * e) * t p := by
      calc
        e * ((e * y * e) * t p) * e = (e * e) * y * e * (t p * e) := by
          simp only [Matrix.mul_assoc]
        _ = (e * y * e) * t p := by rw [he_idem, htpe]
    rw [hfix] at hc
    refine ⟨c, ?_⟩
    calc
      e * y * e = (e * y * e) * e := by simp only [Matrix.mul_assoc, he_idem]
      _ = (e * y * e) * (t p * t p) := by rw [htp2]
      _ = ((e * y * e) * t p) * t p := by simp only [Matrix.mul_assoc]
      _ = (c • e) * t p := by rw [hc]
      _ = c • (e * t p) := by rw [smul_mul_assoc]
      _ = c • t p := by rw [hetp]
  have hcomm_pm : ∀ p q : P, t p * t q = t q * t p ∨ t p * t q = -(t q * t p) := by
    intro p q
    obtain ⟨htp_mem, hetp, htpe, _, htp2⟩ := ht_spec p
    obtain ⟨htq_mem, hetq, htqe, _, htq2⟩ := ht_spec q
    have hsq_mem : (t p * t q) * (t p * t q) ∈ Wspan A 0 := by
      have hpq : t p * t q ∈ Wspan A (p.1 + q.1) := mul_mem_wspan htp_mem htq_mem
      have h := mul_mem_wspan hpq hpq
      rwa [fun_zmod2_add_self] at h
    obtain ⟨lam, hlam_e⟩ := hscalar ((t p * t q) * (t p * t q)) hsq_mem
    have hfix : e * ((t p * t q) * (t p * t q)) * e = (t p * t q) * (t p * t q) := by
      calc
        e * ((t p * t q) * (t p * t q)) * e = (e * t p) * (t q * t p * (t q * e)) := by
          simp only [Matrix.mul_assoc]
        _ = (t p * t q) * (t p * t q) := by
          rw [hetp, htqe]
          simp only [Matrix.mul_assoc]
    rw [hfix] at hlam_e
    have hlam : t p * t q = lam • (t q * t p) := by
      calc
        t p * t q = t p * t q * e := by simp only [Matrix.mul_assoc, htqe]
        _ = t p * t q * (t p * t p) := by rw [htp2]
        _ = t p * t q * (t p * e * t p) := by rw [htpe]
        _ = t p * t q * (t p * (t q * t q) * t p) := by rw [htq2]
        _ = ((t p * t q) * (t p * t q)) * (t q * t p) := by simp only [Matrix.mul_assoc]
        _ = (lam • e) * (t q * t p) := by rw [hlam_e]
        _ = lam • ((e * t q) * t p) := by simp only [smul_mul_assoc, Matrix.mul_assoc]
        _ = lam • (t q * t p) := by rw [hetq]
    have hlam' : t q * t p = lam • (t p * t q) := by
      calc
        t q * t p = (e * t q) * t p := by rw [hetq]
        _ = (t p * t p) * t q * t p := by rw [htp2]
        _ = t p * (t p * t q) * t p := by simp only [Matrix.mul_assoc]
        _ = t p * (lam • (t q * t p)) * t p := by rw [hlam]
        _ = lam • (t p * t q * (t p * t p)) := by
          simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
        _ = lam • (t p * t q * e) := by rw [htp2]
        _ = lam • (t p * t q) := by simp only [Matrix.mul_assoc, htqe]
    have hsq : lam * lam = 1 := by
      have heq : (lam * lam) • (t p * t q) = (1 : ℂ) • (t p * t q) := by
        rw [one_smul, ← smul_smul, ← hlam', ← hlam]
      exact smul_left_cancel_mat (ht_mul_ne p q) heq
    rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
    · left
      rw [hlam, h1, one_smul]
    · right
      rw [hlam, hm1, neg_one_smul]
  let ωfun : P → P → ZMod 2 := fun p q => if t p * t q = t q * t p then 0 else 1
  have hω_comm : ∀ p q : P, t p * t q = zmodSign (ωfun p q) • (t q * t p) := by
    intro p q
    by_cases heq : t p * t q = t q * t p
    · simp only [ωfun, heq, ↓reduceIte, zmodSign_zero, one_smul]
    · simp only [ωfun, heq, ↓reduceIte, zmodSign_one, neg_one_smul]
      exact (hcomm_pm p q).resolve_left heq
  have hω_diag : ∀ p : P, ωfun p p = 0 := by
    intro p
    dsimp only [ωfun]
    rw [if_pos rfl]
  have hω_symm : ∀ p q : P, ωfun p q = ωfun q p := by
    intro p q
    dsimp only [ωfun]
    by_cases heq : t p * t q = t q * t p
    · rw [if_pos heq, if_pos heq.symm]
    · rw [if_neg heq, if_neg (fun h => heq h.symm)]
  have hω_add_left : ∀ p₁ p₂ q : P, ωfun (p₁ + p₂) q = ωfun p₁ q + ωfun p₂ q := by
    intro p₁ p₂ q
    obtain ⟨ht1_mem, het1, _, _, _⟩ := ht_spec p₁
    obtain ⟨ht2_mem, _, ht2e, _, _⟩ := ht_spec p₂
    have h12_mem : t p₁ * t p₂ ∈ Wspan A (p₁ + p₂).1 := mul_mem_wspan ht1_mem ht2_mem
    obtain ⟨c, hc⟩ := h1dim (p₁ + p₂) (t p₁ * t p₂) h12_mem
    have h12_fix : e * (t p₁ * t p₂) * e = t p₁ * t p₂ := by
      calc
        e * (t p₁ * t p₂) * e = (e * t p₁) * (t p₂ * e) := by simp only [Matrix.mul_assoc]
        _ = t p₁ * t p₂ := by rw [het1, ht2e]
    rw [h12_fix] at hc
    have hc_ne : c ≠ 0 := by
      intro h0
      apply ht_mul_ne p₁ p₂
      rw [hc, h0, zero_smul]
    have hway1 : (t p₁ * t p₂) * t q = zmodSign (ωfun (p₁ + p₂) q) • (t q * (t p₁ * t p₂)) := by
      calc
        (t p₁ * t p₂) * t q = (c • t (p₁ + p₂)) * t q := by rw [hc]
        _ = c • (t (p₁ + p₂) * t q) := by rw [smul_mul_assoc]
        _ = c • (zmodSign (ωfun (p₁ + p₂) q) • (t q * t (p₁ + p₂))) := by rw [hω_comm]
        _ = zmodSign (ωfun (p₁ + p₂) q) • (t q * (c • t (p₁ + p₂))) := by
          rw [smul_smul, mul_comm, ← smul_smul, ← mul_smul_comm]
        _ = zmodSign (ωfun (p₁ + p₂) q) • (t q * (t p₁ * t p₂)) := by rw [← hc]
    have hway2 : (t p₁ * t p₂) * t q =
        zmodSign (ωfun p₁ q + ωfun p₂ q) • (t q * (t p₁ * t p₂)) := by
      calc
        (t p₁ * t p₂) * t q = t p₁ * (t p₂ * t q) := by simp only [Matrix.mul_assoc]
        _ = t p₁ * (zmodSign (ωfun p₂ q) • (t q * t p₂)) := by rw [hω_comm p₂ q]
        _ = zmodSign (ωfun p₂ q) • ((t p₁ * t q) * t p₂) := by
          simp only [mul_smul_comm, Matrix.mul_assoc]
        _ = zmodSign (ωfun p₂ q) • ((zmodSign (ωfun p₁ q) • (t q * t p₁)) * t p₂) := by
          rw [hω_comm p₁ q]
        _ = (zmodSign (ωfun p₂ q) * zmodSign (ωfun p₁ q)) • (t q * (t p₁ * t p₂)) := by
          simp only [smul_mul_assoc, smul_smul, Matrix.mul_assoc]
        _ = zmodSign (ωfun p₁ q + ωfun p₂ q) • (t q * (t p₁ * t p₂)) := by
          rw [mul_comm, zmodSign_add]
    have hsign_eq : zmodSign (ωfun (p₁ + p₂) q) = zmodSign (ωfun p₁ q + ωfun p₂ q) :=
      smul_left_cancel_mat (ht_triple_ne q p₁ p₂) (hway1.symm.trans hway2)
    exact zmodSign_inj hsign_eq
  have hω_zero_left : ∀ q : P, ωfun 0 q = 0 := by
    intro q
    have h := hω_add_left 0 0 q
    rw [zero_add] at h
    exact add_left_cancel (by rw [← h, add_zero])
  have hω_smul_left : ∀ (c : ZMod 2) (p q : P), ωfun (c • p) q = c • ωfun p q := by
    intro c p q
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, hω_zero_left]
    · simp only [one_smul]
  have hω_add_right : ∀ p q₁ q₂ : P, ωfun p (q₁ + q₂) = ωfun p q₁ + ωfun p q₂ := by
    intro p q₁ q₂
    rw [hω_symm p (q₁ + q₂), hω_add_left q₁ q₂ p, hω_symm q₁ p, hω_symm q₂ p]
  have hω_smul_right : ∀ (p : P) (c : ZMod 2) (q : P), ωfun p (c • q) = c • ωfun p q := by
    intro p c q
    rw [hω_symm p (c • q), hω_smul_left c q p, hω_symm q p]
  let ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun p => {
      toFun := fun q => ωfun p q
      map_add' := fun q₁ q₂ => hω_add_right p q₁ q₂
      map_smul' := fun c q => hω_smul_right p c q
    }
    map_add' := fun p₁ p₂ => by
      ext q
      exact hω_add_left p₁ p₂ q
    map_smul' := fun c p => by
      ext q
      exact hω_smul_left c p q
  }
  refine ⟨e, P, t, ω, he_mem, he_herm, he_idem, hfe_ne, ?_, ht_spec, hω_diag, hω_comm⟩
  intro p hp x hx
  by_contra hne
  exact hp ⟨x, hx, hne⟩

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmodSign_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : zmodSign a = -1 := by
  simp [zmodSign, ha]

private lemma zmod2_add_self_mod {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc x + x
      = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := by rw [← add_smul]
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private lemma Wspan_mul_mem {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) {p q : ι → ZMod 2} {x y : Matrix n n ℂ}
    (hx : x ∈ Wspan A p) (hy : y ∈ Wspan A q) : x * y ∈ Wspan A (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l1, hl1, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨l2, hl2, rfl⟩
      refine Submodule.subset_span ⟨l1 ++ l2, ?_, ?_⟩
      · funext i
        rw [← hl1, ← hl2]
        simp [parity, List.count_append]
      · rw [List.map_append, List.prod_append]
    | zero => simp
    | add y1 y2 _ _ hy1 hy2 =>
      rw [mul_add]
      exact (Wspan A (p + q)).add_mem hy1 hy2
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact (Wspan A (p + q)).smul_mem c hy
  | zero => simp
  | add x1 x2 _ _ hx1 hx2 =>
    rw [add_mul]
    exact (Wspan A (p + q)).add_mem hx1 hx2
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact (Wspan A (p + q)).smul_mem c hx

private def signProd {n : Type} [Fintype n] [DecidableEq n]
    (e : Matrix n n ℂ) : ∀ {m : ℕ}, (Fin m → Matrix n n ℂ) → (Fin m → ZMod 2) → Matrix n n ℂ
  | 0, _, _ => e
  | _ + 1, g, v =>
      (if v 0 = 0 then e else g 0) * signProd e (fun j => g j.succ) (fun j => v j.succ)

private lemma signProd_zero {n : Type} [Fintype n] [DecidableEq n]
    {e : Matrix n n ℂ} (he : e * e = e) :
    ∀ {m : ℕ} (g : Fin m → Matrix n n ℂ), signProd e g 0 = e
  | 0, _ => rfl
  | _ + 1, g => by
      change (if (0 : ZMod 2) = 0 then e else g 0) *
        signProd e (fun j => g j.succ) 0 = e
      simp only [ite_true]
      rw [signProd_zero he (fun j => g j.succ), he]

private lemma signProd_fix {n : Type} [Fintype n] [DecidableEq n]
    {e : Matrix n n ℂ} (he : e * e = e) :
    ∀ {m : ℕ} (g : Fin m → Matrix n n ℂ) (v : Fin m → ZMod 2),
      (∀ j, e * g j = g j ∧ g j * e = g j) →
      e * signProd e g v = signProd e g v ∧ signProd e g v * e = signProd e g v
  | 0, _, _, _ => ⟨he, he⟩
  | _ + 1, g, v, hge => by
      have ih := signProd_fix he (fun j => g j.succ) (fun j => v j.succ) (fun j => hge j.succ)
      have ha : e * (if v 0 = 0 then e else g 0) = (if v 0 = 0 then e else g 0) ∧
          (if v 0 = 0 then e else g 0) * e = (if v 0 = 0 then e else g 0) := by
        by_cases h : v 0 = 0
        · simp [h, he]
        · simp [h, hge 0]
      constructor
      · simp only [signProd, ← Matrix.mul_assoc, ha.1]
      · simp only [signProd, Matrix.mul_assoc, ih.2]

private lemma signProd_comm_elem {n : Type} [Fintype n] [DecidableEq n]
    {e x : Matrix n n ℂ} :
    ∀ {m : ℕ} (g : Fin m → Matrix n n ℂ) (v : Fin m → ZMod 2),
      (e * x = x ∧ x * e = x) →
      (∀ j, x * g j = g j * x) →
      x * signProd e g v = signProd e g v * x
  | 0, _, _, hx, _ => by simp only [signProd, hx.1, hx.2]
  | _ + 1, g, v, hx, hxg => by
      have ih := signProd_comm_elem (e := e) (x := x) (fun j => g j.succ) (fun j => v j.succ)
        hx (fun j => hxg j.succ)
      have ha : x * (if v 0 = 0 then e else g 0) = (if v 0 = 0 then e else g 0) * x := by
        by_cases h : v 0 = 0
        · simp [h, hx.1, hx.2]
        · simp [h, hxg 0]
      simp only [signProd]
      rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private lemma ite_mul_ite {n : Type} [Fintype n] [DecidableEq n]
    {e g : Matrix n n ℂ} (he : e * e = e) (hge : e * g = g) (hge' : g * e = g) (hgg : g * g = e)
    (a b : ZMod 2) :
    (if a + b = 0 then e else g) = (if a = 0 then e else g) * (if b = 0 then e else g) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [he]
  · simp [h10, hge]
  · simp [h10, hge']
  · simp [h11, h10, hgg]

private lemma signProd_add {n : Type} [Fintype n] [DecidableEq n]
    {e : Matrix n n ℂ} (he : e * e = e) :
    ∀ {m : ℕ} (g : Fin m → Matrix n n ℂ) (v w : Fin m → ZMod 2),
      (∀ j, e * g j = g j ∧ g j * e = g j) →
      (∀ j, g j * g j = e) →
      (∀ j1 j2, g j1 * g j2 = g j2 * g j1) →
      signProd e g (v + w) = signProd e g v * signProd e g w
  | 0, _, _, _, _, _, _ => he.symm
  | m + 1, g, v, w, hge, hgg, hcomm => by
      have ih := signProd_add he (fun j => g j.succ) (fun j => v j.succ) (fun j => w j.succ)
        (fun j => hge j.succ) (fun j => hgg j.succ) (fun j1 j2 => hcomm j1.succ j2.succ)
      have ha12 : (if v 0 + w 0 = 0 then e else g 0) =
          (if v 0 = 0 then e else g 0) * (if w 0 = 0 then e else g 0) :=
        ite_mul_ite he (hge 0).1 (hge 0).2 (hgg 0) (v 0) (w 0)
      have ha2_fix : e * (if w 0 = 0 then e else g 0) = (if w 0 = 0 then e else g 0) ∧
          (if w 0 = 0 then e else g 0) * e = (if w 0 = 0 then e else g 0) := by
        by_cases h : w 0 = 0
        · simp [h, he]
        · simp [h, hge 0]
      have ha2_comm : (if w 0 = 0 then e else g 0) *
          signProd e (fun j => g j.succ) (fun j => v j.succ) =
          signProd e (fun j => g j.succ) (fun j => v j.succ) *
          (if w 0 = 0 then e else g 0) :=
        signProd_comm_elem (fun j => g j.succ) (fun j => v j.succ) ha2_fix (fun j => by
          by_cases h : w 0 = 0
          · simp [h, (hge j.succ).1, (hge j.succ).2]
          · simp [h, hcomm 0 j.succ])
      have hmul_swap : ∀ (a1 a2 b1 b2 : Matrix n n ℂ), a2 * b1 = b1 * a2 →
          (a1 * a2) * (b1 * b2) = (a1 * b1) * (a2 * b2) := fun a1 a2 b1 b2 hc => by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc a2 b1 b2, hc, Matrix.mul_assoc, ← Matrix.mul_assoc]
      have hvw0 : (v + w) 0 = v 0 + w 0 := rfl
      have hvws : (fun j : Fin m => (v + w) j.succ) = (fun j : Fin m => v j.succ) + (fun j : Fin m => w j.succ) := rfl
      simp only [signProd]
      rw [hvw0, hvws, ha12, ih]
      exact hmul_swap _ _ _ _ ha2_comm

private lemma signProd_mem_Wspan {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) {e : Matrix n n ℂ} (he0 : e ∈ Wspan A 0) :
    ∀ {m : ℕ} (g : Fin m → Matrix n n ℂ) (w : Fin m → ι → ZMod 2) (v : Fin m → ZMod 2),
      (∀ j, g j ∈ Wspan A (w j)) →
      signProd e g v ∈ Wspan A (∑ j : Fin m, v j • w j)
  | 0, _, _, _, _ => by simpa [signProd] using he0
  | _ + 1, g, w, v, hg => by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have ha : (if v 0 = 0 then e else g 0) ∈ Wspan A (v 0 • w 0) := by
        rcases zmod2_cases (v 0) with hv | hv
        · simpa [hv] using he0
        · simpa [hv, h10] using hg 0
      have hb := signProd_mem_Wspan A he0 (fun j => g j.succ) (fun j => w j.succ)
        (fun j => v j.succ) (fun j => hg j.succ)
      rw [Fin.sum_univ_succ]
      exact Wspan_mul_mem A ha hb

open Classical in
private lemma char_proj_orth {I n : Type}
    [AddCommGroup I] [Module (ZMod 2) I] [Fintype I]
    [Fintype n] [DecidableEq n]
    (s : I → Matrix n n ℂ)
    (hs_add : ∀ p q : I, s (p + q) = s p * s q)
    (hsum_I : ∀ ψ : Module.Dual (ZMod 2) I,
      ∑ p : I, zmodSign (ψ p) = if ψ = 0 then (Fintype.card I : ℂ) else 0)
    (χ₁ χ₂ : Module.Dual (ZMod 2) I) :
    ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) *
    ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₂ p) • s p) =
      if χ₁ = χ₂ then ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) else 0 := by
  have hcard_pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  have hstep1 : (∑ p : I, zmodSign (χ₁ p) • s p) * (∑ q : I, zmodSign (χ₂ q) • s q) =
      ∑ p : I, ∑ q : I, (zmodSign (χ₁ p) * zmodSign (χ₂ q)) • (s p * s q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hstep2 : ∑ p : I, ∑ q : I, (zmodSign (χ₁ p) * zmodSign (χ₂ q)) • (s p * s q) =
      ∑ p : I, ∑ r : I, (zmodSign (χ₁ p) * zmodSign (χ₂ (p + r))) • (s p * s (p + r)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Equiv.sum_comp (Equiv.addLeft p)
      (fun q : I => (zmodSign (χ₁ p) * zmodSign (χ₂ q)) • (s p * s q))).symm
  have hstep3 : ∑ p : I, ∑ r : I, (zmodSign (χ₁ p) * zmodSign (χ₂ (p + r))) • (s p * s (p + r)) =
      ∑ p : I, ∑ r : I, zmodSign ((χ₁ + χ₂) p) • (zmodSign (χ₂ r) • s r) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have hsr : s p * s (p + r) = s r := by
      rw [← hs_add, ← add_assoc, zmod2_add_self_mod p, zero_add]
    have hsign : zmodSign (χ₁ p) * zmodSign (χ₂ (p + r)) =
        zmodSign ((χ₁ + χ₂) p) * zmodSign (χ₂ r) := by
      rw [map_add, zmodSign_add, LinearMap.add_apply, zmodSign_add, mul_assoc]
    rw [hsr, hsign, smul_smul]
  have hstep4 : ∑ p : I, ∑ r : I, zmodSign ((χ₁ + χ₂) p) • (zmodSign (χ₂ r) • s r) =
      (∑ p : I, zmodSign ((χ₁ + χ₂) p)) • ∑ r : I, zmodSign (χ₂ r) • s r := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum]
  have hmul : (c • ∑ p : I, zmodSign (χ₁ p) • s p) * (c • ∑ q : I, zmodSign (χ₂ q) • s q) =
      (c * c) • ((∑ p : I, zmodSign ((χ₁ + χ₂) p)) • ∑ r : I, zmodSign (χ₂ r) • s r) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hstep1, hstep2, hstep3, hstep4]
  change (c • ∑ p : I, zmodSign (χ₁ p) • s p) * (c • ∑ q : I, zmodSign (χ₂ q) • s q) =
    if χ₁ = χ₂ then c • ∑ p : I, zmodSign (χ₁ p) • s p else 0
  rw [hmul, hsum_I (χ₁ + χ₂)]
  have hiff : χ₁ + χ₂ = 0 ↔ χ₁ = χ₂ := by
    constructor
    · intro h
      have := congrArg (fun χ => χ + χ₂) h
      simpa [add_assoc, zmod2_add_self_mod] using this
    · rintro rfl
      exact zmod2_add_self_mod χ₁
  by_cases h : χ₁ = χ₂
  · simp only [h, zmod2_add_self_mod, ite_true, smul_smul]
    have hcc : c * c * (Fintype.card I : ℂ) = c := by
      simp [c, hcard_ne]
    rw [hcc]
  · simp only [mt hiff.mp h, h, ite_false, zero_smul, smul_zero]

open Classical in
private theorem q3_partB
    (hT4 : ∀ {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [FiniteDimensional (ZMod 2) P]
      (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2), (∀ x, ω x x = 0) →
      ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
        Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I)
    {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ)
    (f : Matrix n n ℂ) (e : Matrix n n ℂ)
    (he0 : e ∈ Wspan A 0) (he_idem : e * e = e) (hfe : f * e ≠ 0)
    (P : Submodule (ZMod 2) (ι → ZMod 2))
    (t : P → Matrix n n ℂ)
    (ht : ∀ p : P, t p ∈ Wspan A p.1 ∧ e * t p = t p ∧ t p * e = t p ∧
      (t p).IsHermitian ∧ t p * t p = e)
    (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2) (hω_alt : ∀ p, ω p p = 0)
    (hω_comm : ∀ p q, t p * t q = zmodSign (ω p q) • (t q * t p)) :
    ∃ (I : Submodule (ZMod 2) (ι → ZMod 2))
      (s : I → Matrix n n ℂ)
      (χ₀ : Module.Dual (ZMod 2) I),
      I ≤ P ∧
      Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I ∧
      (∀ p : I, s p ∈ Wspan A p.1) ∧
      (s 0 = e) ∧
      (∀ p : I, e * s p = s p ∧ s p * e = s p) ∧
      (∀ p q : I, s (p + q) = s p * s q) ∧
      (∀ χ₁ χ₂ : Module.Dual (ZMod 2) I,
        ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) *
        ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₂ p) • s p) =
          if χ₁ = χ₂ then ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) else 0) ∧
      f * ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₀ p) • s p) ≠ 0 := by
  obtain ⟨I', hI'_iso, hI'_dim⟩ := hT4 ω hω_alt
  let I : Submodule (ZMod 2) (ι → ZMod 2) := I'.map P.subtype
  have hIP : I ≤ P := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hI_dim : Module.finrank (ZMod 2) I = Module.finrank (ZMod 2) I' :=
    (Submodule.equivMapOfInjective P.subtype Subtype.val_injective I').finrank_eq.symm
  have hdim : Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I := by
    omega
  have hmemI' : ∀ x : I, (⟨x.1, hIP x.2⟩ : P) ∈ I' := by
    intro x
    rcases x.2 with ⟨y, hy, hxy⟩
    have : (⟨x.1, hIP x.2⟩ : P) = y := Subtype.ext hxy.symm
    exact this ▸ hy
  let b := Module.finBasis (ZMod 2) I
  let k := Module.finrank (ZMod 2) I
  let g : Fin k → Matrix n n ℂ := fun j => t ⟨(b j).1, hIP (b j).2⟩
  have hge : ∀ j, e * g j = g j ∧ g j * e = g j := fun j =>
    ⟨(ht ⟨(b j).1, hIP (b j).2⟩).2.1, (ht ⟨(b j).1, hIP (b j).2⟩).2.2.1⟩
  have hgg : ∀ j, g j * g j = e := fun j => (ht ⟨(b j).1, hIP (b j).2⟩).2.2.2.2
  have hcomm : ∀ j1 j2, g j1 * g j2 = g j2 * g j1 := fun j1 j2 => by
    have hω0 : ω ⟨(b j1).1, hIP (b j1).2⟩ ⟨(b j2).1, hIP (b j2).2⟩ = 0 :=
      hI'_iso _ (hmemI' (b j1)) _ (hmemI' (b j2))
    simpa [g, hω0, zmodSign] using hω_comm ⟨(b j1).1, hIP (b j1).2⟩ ⟨(b j2).1, hIP (b j2).2⟩
  have hgW : ∀ j, g j ∈ Wspan A (b j).1 := fun j => (ht ⟨(b j).1, hIP (b j).2⟩).1
  let s : I → Matrix n n ℂ := fun p => signProd e g (fun j => b.repr p j)
  have hs_Wspan : ∀ p : I, s p ∈ Wspan A p.1 := by
    intro p
    have hp := signProd_mem_Wspan A he0 g (fun j => (b j).1) (fun j => b.repr p j) hgW
    have hsum : ∑ j : Fin k, (b.repr p j) • (b j).1 = p.1 := by
      have hsub := congrArg I.subtype (b.sum_repr p)
      rw [map_sum] at hsub
      simpa [map_smul] using hsub
    rwa [hsum] at hp
  have hs_zero : s 0 = e := by
    change signProd e g (fun j => b.repr 0 j) = e
    have h0 : (fun j => b.repr 0 j) = (0 : Fin k → ZMod 2) := by funext j; simp
    rw [h0, signProd_zero he_idem g]
  have hs_fix : ∀ p : I, e * s p = s p ∧ s p * e = s p :=
    fun p => signProd_fix he_idem g (fun j => b.repr p j) hge
  have hs_add : ∀ p q : I, s (p + q) = s p * s q := by
    intro p q
    change signProd e g (fun j => b.repr (p + q) j) =
      signProd e g (fun j => b.repr p j) * signProd e g (fun j => b.repr q j)
    have hadd_v : (fun j => b.repr (p + q) j) =
        (fun j => b.repr p j) + (fun j => b.repr q j) := by
      funext j; simp [map_add]
    rw [hadd_v]
    exact signProd_add he_idem g (fun j => b.repr p j) (fun j => b.repr q j) hge hgg hcomm
  let eDual : I ≃ Module.Dual (ZMod 2) I := (b.equiv b.dualBasis (Equiv.refl _)).toEquiv
  let _ : Fintype (Module.Dual (ZMod 2) I) := Fintype.ofEquiv I eDual
  have hcard_dual : Fintype.card (Module.Dual (ZMod 2) I) = Fintype.card I :=
    Fintype.card_congr eDual.symm
  have hcard_pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  have hsum_I : ∀ ψ : Module.Dual (ZMod 2) I,
      ∑ p : I, zmodSign (ψ p) = if ψ = 0 then (Fintype.card I : ℂ) else 0 := by
    intro ψ
    by_cases hψ : ψ = 0
    · simp [hψ, zmodSign_zero]
    · simp only [hψ, ite_false]
      have hex : ∃ p0 : I, ψ p0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hψ (LinearMap.ext h)
      rcases hex with ⟨p0, hp0⟩
      have hS : ∑ p : I, zmodSign (ψ p) = -(∑ p : I, zmodSign (ψ p)) := by
        calc ∑ p : I, zmodSign (ψ p)
            = ∑ p : I, zmodSign (ψ (p + p0)) := (Equiv.sum_comp (Equiv.addRight p0) _).symm
          _ = ∑ p : I, zmodSign (ψ p) * zmodSign (ψ p0) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [map_add, zmodSign_add]
          _ = ∑ p : I, -zmodSign (ψ p) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [zmodSign_of_ne_zero hp0, mul_neg_one]
          _ = -(∑ p : I, zmodSign (ψ p)) := Finset.sum_neg_distrib _
      have h2 : (2 : ℂ) * ∑ p : I, zmodSign (ψ p) = 0 := by linear_combination hS
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsum_dual : ∀ p : I,
      ∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p) =
        if p = 0 then (Fintype.card I : ℂ) else 0 := by
    intro p
    by_cases hp : p = 0
    · simp [hp, zmodSign_zero, hcard_dual]
    · simp only [hp, ite_false]
      have hex : ∃ j : Fin k, b.repr p j ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        apply b.repr.injective
        ext j
        simpa using h j
      rcases hex with ⟨j, hj⟩
      let χ1 : Module.Dual (ZMod 2) I := b.coord j
      have hχ1p : χ1 p ≠ 0 := by simpa [χ1] using hj
      have hS : ∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p) =
          -(∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)) := by
        calc ∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)
            = ∑ χ : Module.Dual (ZMod 2) I, zmodSign ((χ + χ1) p) :=
                (Equiv.sum_comp (Equiv.addRight χ1) _).symm
          _ = ∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p) * zmodSign (χ1 p) := by
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [LinearMap.add_apply, zmodSign_add]
          _ = ∑ χ : Module.Dual (ZMod 2) I, -zmodSign (χ p) := by
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [zmodSign_of_ne_zero hχ1p, mul_neg_one]
          _ = -(∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)) := Finset.sum_neg_distrib _
      have h2 : (2 : ℂ) * ∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p) = 0 := by
        linear_combination hS
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  let E : Module.Dual (ZMod 2) I → Matrix n n ℂ :=
    fun χ => c • ∑ p : I, zmodSign (χ p) • s p
  have hE_orth : ∀ χ₁ χ₂ : Module.Dual (ZMod 2) I,
      E χ₁ * E χ₂ = if χ₁ = χ₂ then E χ₁ else 0 :=
    char_proj_orth s hs_add hsum_I
  have hE_sum : ∑ χ : Module.Dual (ZMod 2) I, E χ = e := by
    have h1 : ∑ χ : Module.Dual (ZMod 2) I, E χ =
        c • ∑ χ : Module.Dual (ZMod 2) I, ∑ p : I, zmodSign (χ p) • s p := by
      simp only [E, ← Finset.smul_sum]
    have h2 : ∑ χ : Module.Dual (ZMod 2) I, ∑ p : I, zmodSign (χ p) • s p =
        ∑ p : I, (∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)) • s p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_smul]
    have h3 : ∑ p : I, (∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)) • s p =
        (Fintype.card I : ℂ) • s 0 := by
      calc ∑ p : I, (∑ χ : Module.Dual (ZMod 2) I, zmodSign (χ p)) • s p
          = ∑ p : I, (if p = 0 then (Fintype.card I : ℂ) else 0) • s p := by
              refine Finset.sum_congr rfl fun p _ => by rw [hsum_dual p]
        _ = (Fintype.card I : ℂ) • s 0 := by simp
    rw [h1, h2, h3, smul_smul, show c * (Fintype.card I : ℂ) = 1 by
      exact inv_mul_cancel₀ hcard_ne, one_smul, hs_zero]
  have hex_χ : ∃ χ₀ : Module.Dual (ZMod 2) I, f * E χ₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hfe
    rw [← hE_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => h χ
  obtain ⟨χ₀, hχ₀⟩ := hex_χ
  exact ⟨I, s, χ₀, hIP, hdim, hs_Wspan, hs_zero, hs_fix, hs_add, hE_orth, hχ₀⟩

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self a)

private lemma zmodSign_mul_self (a : ZMod 2) : zmodSign a * zmodSign a = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [zmodSign, h10]

private lemma vec_sub_eq_add {ι : Type} (u v : ι → ZMod 2) : u - v = u + v := by
  funext i
  change u i - v i = u i + v i
  rw [sub_eq_add_neg, zmod2_neg_eq]

private lemma dual_add_self {ι : Type} [DecidableEq ι]
    {I : Submodule (ZMod 2) (ι → ZMod 2)} (χ : Module.Dual (ZMod 2) I) : χ + χ = 0 := by
  ext p
  change χ p + χ p = 0
  exact zmod2_add_self (χ p)

private lemma parity_cons {ι : Type} [DecidableEq ι] (a : ι) (l : List ι) :
    parity (a :: l) = Pi.single a 1 + parity l := by
  funext i
  by_cases h : i = a
  · subst h
    simp [parity, add_comm]
  · simp [parity, h, Ne.symm h]

private def freeParitySpan {ι : Type} [DecidableEq ι] (p : ι → ZMod 2) :
    Submodule ℂ (FreeAlgebra ℂ ι) :=
  Submodule.span ℂ {x | ∃ l : List ι, parity l = p ∧ x = (l.map (FreeAlgebra.ι ℂ)).prod}

private def gVec {ι : Type} (g : ι → Bool) : ι → ZMod 2 :=
  fun i => if g i then 1 else 0

private def dot2 {ι : Type} [Fintype ι] (u v : ι → ZMod 2) : ZMod 2 :=
  ∑ i : ι, u i * v i

private lemma dot2_zero_right {ι : Type} [Fintype ι] (u : ι → ZMod 2) : dot2 u 0 = 0 := by
  simp [dot2]

private lemma dot2_add_right {ι : Type} [Fintype ι] (u v w : ι → ZMod 2) :
    dot2 u (v + w) = dot2 u v + dot2 u w := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

private lemma dot2_single_right {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → ZMod 2) (a : ι) : dot2 u (Pi.single a 1) = u a := by
  simp only [dot2]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma dot2_smul_right {ι : Type} [Fintype ι]
    (u : ι → ZMod 2) (c : ZMod 2) (v : ι → ZMod 2) :
    dot2 u (c • v) = c * dot2 u v := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sgn_eq_zmodSign_gVec {ι : Type} (g : ι → Bool) (i : ι) :
    sgn (g i) = zmodSign (gVec g i) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  cases h : g i <;> simp [sgn, zmodSign, gVec, h, h10]

private lemma evalSigned_prod_list {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (g : ι → Bool) (l : List ι) :
    evalSigned A g (l.map (FreeAlgebra.ι ℂ)).prod =
      zmodSign (dot2 (gVec g) (parity l)) • (l.map A).prod := by
  induction l with
  | nil =>
    simp [parity_nil, dot2_zero_right, zmodSign]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    have hgen : evalSigned A g (FreeAlgebra.ι ℂ a) = sgn (g a) • A a := by
      simp [evalSigned]
    rw [hgen, sgn_eq_zmodSign_gVec, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← zmodSign_add, parity_cons, dot2_add_right, dot2_single_right]

private lemma evalSigned_false_prod_list {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (l : List ι) :
    evalSigned A (fun _ => false) (l.map (FreeAlgebra.ι ℂ)).prod = (l.map A).prod := by
  rw [evalSigned_prod_list]
  have h0 : gVec (fun _ : ι => false) = 0 := by funext i; simp [gVec]
  simp [h0, dot2, zmodSign]

private lemma evalSigned_eq_of_mem_freeParitySpan {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (g : ι → Bool) (p : ι → ZMod 2)
    {X : FreeAlgebra ℂ ι} (hX : X ∈ freeParitySpan p) :
    evalSigned A g X = zmodSign (dot2 (gVec g) p) • evalSigned A (fun _ => false) X := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨l, hl, rfl⟩
    rw [evalSigned_prod_list, evalSigned_false_prod_list, hl]
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy, smul_add]
  · intro c x _ hx
    rw [map_smul, map_smul, hx, smul_comm]

private lemma exists_lift_of_mem_Wspan {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (p : ι → ZMod 2)
    {x : Matrix n n ℂ} (hx : x ∈ Wspan A p) :
    ∃ X ∈ freeParitySpan p, evalSigned A (fun _ => false) X = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨(l.map (FreeAlgebra.ι ℂ)).prod,
      Submodule.subset_span ⟨l, hl, rfl⟩,
      evalSigned_false_prod_list A l⟩
  · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · rintro y z _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
    exact ⟨Y + Z, Submodule.add_mem _ hY hZ, map_add _ Y Z⟩
  · rintro c y _ ⟨Y, hY, rfl⟩
    exact ⟨c • Y, Submodule.smul_mem _ c hY, map_smul _ c Y⟩

private lemma prod_list_mem_adjoin {ι n : Type} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (l : List ι) :
    (l.map A).prod ∈ Algebra.adjoin ℂ (Set.range A) := by
  induction l with
  | nil =>
    simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨a, rfl⟩) ih

private lemma Wspan_le_adjoin {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (p : ι → ZMod 2) {x : Matrix n n ℂ} (hx : x ∈ Wspan A p) :
    x ∈ Algebra.adjoin ℂ (Set.range A) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, _, rfl⟩
    exact prod_list_mem_adjoin A l
  · exact Subalgebra.zero_mem _
  · intro y z _ _ hy hz
    exact Subalgebra.add_mem _ hy hz
  · intro c y _ hy
    exact Subalgebra.smul_mem _ hy c

private lemma prod_list_mul_reverse {ι n : Type} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA2 : ∀ i, A i * A i = 1) (l : List ι) :
    (l.map A).prod * (l.reverse.map A).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
               List.prod_append, List.map_nil, List.prod_nil, mul_one]
    calc A a * (t.map A).prod * ((t.reverse.map A).prod * A a)
        = A a * ((t.map A).prod * (t.reverse.map A).prod) * A a := by
            simp only [Matrix.mul_assoc]
      _ = A a * 1 * A a := by rw [ih]
      _ = A a * A a := by rw [Matrix.mul_one]
      _ = 1 := hA2 a

private lemma prod_reverse_mul_list {ι n : Type} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA2 : ∀ i, A i * A i = 1) (l : List ι) :
    (l.reverse.map A).prod * (l.map A).prod = 1 := by
  simpa [List.reverse_reverse] using prod_list_mul_reverse A hA2 l.reverse

private lemma nodup_count {ι : Type} [DecidableEq ι] {l : List ι} (hnd : l.Nodup) (i : ι) :
    l.count i = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : i = a
    · subst h
      simp [List.count_eq_zero.mpr hnd.1]
    · simp [h, Ne.symm h, ih hnd.2]

private noncomputable def listOfVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : List ι :=
  (Finset.univ.filter fun i => v i = 1).toList

private lemma parity_listOfVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : parity (listOfVec v) = v := by
  funext i
  simp only [parity, listOfVec]
  rw [nodup_count (Finset.nodup_toList _)]
  rcases zmod2_cases (v i) with hi | hi
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [hi, h01]
  · simp [hi]

private def gChar {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Submodule (ZMod 2) (ι → ZMod 2)) (g : ι → Bool) : Module.Dual (ZMod 2) I where
  toFun p := dot2 (gVec g) p.1
  map_add' p q := dot2_add_right (gVec g) p.1 q.1
  map_smul' c p := by
    change dot2 (gVec g) (c • p.1) = c * dot2 (gVec g) p.1
    exact dot2_smul_right (gVec g) c p.1

private lemma gChar_surjective {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Submodule (ZMod 2) (ι → ZMod 2)) : Function.Surjective (gChar I) := by
  intro ψ
  obtain ⟨K, hIK⟩ := Submodule.exists_isCompl I
  let ψ_ext : Module.Dual (ZMod 2) (ι → ZMod 2) := ψ.comp (I.projectionOnto K hIK)
  let g : ι → Bool := fun i => decide (ψ_ext (Pi.single i 1) = 1)
  have hg_eq : ∀ i, gVec g i = ψ_ext (Pi.single i 1) := by
    intro i
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases (ψ_ext (Pi.single i 1)) with h0 | h1
    · simp [gVec, g, h0, h01]
    · simp [gVec, g, h1]
  refine ⟨g, ?_⟩
  ext p
  change dot2 (gVec g) p.1 = ψ p
  have hdecomp : p.1 = ∑ i : ι, p.1 i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  calc dot2 (gVec g) p.1
      = ∑ i : ι, p.1 i * ψ_ext (Pi.single i 1) := by
          simp only [dot2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_eq i, mul_comm]
    _ = ∑ i : ι, ψ_ext (p.1 i • Pi.single i 1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    _ = ψ_ext (∑ i : ι, p.1 i • Pi.single i 1) := (map_sum ψ_ext _ _).symm
    _ = ψ_ext p.1 := by rw [← hdecomp]
    _ = ψ p := congrArg ψ (Submodule.projectionOnto_apply_left hIK p)

private lemma fintype_card_eq_two_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [Fintype V] : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have e := (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]

open scoped Classical in
private theorem q3_partC
    {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA2 : ∀ i, A i * A i = 1)
    (f e : Matrix n n ℂ)
    (P : Submodule (ZMod 2) (ι → ZMod 2))
    (hP_zero : ∀ p : ι → ZMod 2, p ∉ P → ∀ x ∈ Wspan A p, e * x * e = 0)
    (I : Submodule (ZMod 2) (ι → ZMod 2)) [Fintype I]
    (hIP : I ≤ P)
    (hdim : Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I)
    (s : I → Matrix n n ℂ)
    (hs_mem : ∀ p : I, s p ∈ Wspan A p.1)
    (hs_e : ∀ p : I, e * s p = s p ∧ s p * e = s p)
    (χ₀ : Module.Dual (ZMod 2) I)
    (hE_orth : ∀ χ₁ χ₂ : Module.Dual (ZMod 2) I,
      ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) *
      ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₂ p) • s p) =
        if χ₁ = χ₂ then ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₁ p) • s p) else 0)
    (hE_nz : f * ((Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ₀ p) • s p) ≠ 0) :
    ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
      f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
      (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
        if k = l then evalSigned A g (Q k) else 0) ∧
      ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
        u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u' := by
  let _ := hIP
  let E (χ : Module.Dual (ZMod 2) I) : Matrix n n ℂ :=
    (Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ p) • s p
  let f0 : Matrix n n ℂ := E χ₀
  have hf0_mem : f0 ∈ Algebra.adjoin ℂ (Set.range A) := by
    refine Subalgebra.smul_mem _ ?_ _
    refine Subalgebra.sum_mem _ fun p _ => ?_
    exact Subalgebra.smul_mem _ (Wspan_le_adjoin A p.1 (hs_mem p)) _
  have hE_e_left : ∀ χ, e * E χ = E χ := by
    intro χ
    simp only [E, mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(hs_e p).1]
  have hE_e_right : ∀ χ, E χ * e = E χ := by
    intro χ
    simp only [E, smul_mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(hs_e p).2]
  have hS_ex : ∀ p : I, ∃ X ∈ freeParitySpan p.1, evalSigned A (fun _ => false) X = s p :=
    fun p => exists_lift_of_mem_Wspan A p.1 (hs_mem p)
  choose S_lift hS_mem hS_eval using hS_ex
  let E_lift (χ : Module.Dual (ZMod 2) I) : FreeAlgebra ℂ ι :=
    (Fintype.card I : ℂ)⁻¹ • ∑ p : I, zmodSign (χ p) • S_lift p
  have hE_eval : ∀ g (χ : Module.Dual (ZMod 2) I),
      evalSigned A g (E_lift χ) = E (χ + gChar I g) := by
    intro g χ
    simp only [E_lift, E, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [evalSigned_eq_of_mem_freeParitySpan A g p.1 (hS_mem p), hS_eval p, smul_smul,
        ← zmodSign_add]
    rfl
  let Q_quot := (ι → ZMod 2) ⧸ P
  let rep : Q_quot → (ι → ZMod 2) := fun q => q.out
  have hrep_mk : ∀ q : Q_quot, Submodule.Quotient.mk (p := P) (rep q) = q :=
    fun q => Quotient.out_eq q
  have hrep_not_mem : ∀ q₁ q₂ : Q_quot, q₁ ≠ q₂ → rep q₁ + rep q₂ ∉ P := by
    intro q₁ q₂ hne hmem
    apply hne
    rw [← hrep_mk q₁, ← hrep_mk q₂, Submodule.Quotient.eq, vec_sub_eq_add]
    exact hmem
  let U_lift (q : Q_quot) : FreeAlgebra ℂ ι :=
    ((listOfVec (rep q)).map (FreeAlgebra.ι ℂ)).prod
  let U_rev (q : Q_quot) : FreeAlgebra ℂ ι :=
    ((listOfVec (rep q)).reverse.map (FreeAlgebra.ι ℂ)).prod
  let u (q : Q_quot) : Matrix n n ℂ :=
    ((listOfVec (rep q)).map A).prod
  let u' (q : Q_quot) : Matrix n n ℂ :=
    ((listOfVec (rep q)).reverse.map A).prod
  let Q_pair (q : Q_quot) (χ : Module.Dual (ZMod 2) I) : FreeAlgebra ℂ ι :=
    U_lift q * E_lift χ * U_rev q
  have hQ_eval : ∀ g q χ,
      evalSigned A g (Q_pair q χ) = u q * E (χ + gChar I g) * u' q := by
    intro g q χ
    simp only [Q_pair, map_mul, U_lift, U_rev]
    rw [evalSigned_prod_list, evalSigned_prod_list, hE_eval,
        parity_reverse, parity_listOfVec]
    have hsq : zmodSign (dot2 (gVec g) (rep q)) * zmodSign (dot2 (gVec g) (rep q)) = 1 :=
      zmodSign_mul_self _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, one_smul]
    rfl
  have hQ_orth : ∀ g q₁ q₂ χ₁ χ₂,
      evalSigned A g (Q_pair q₁ χ₁) * evalSigned A g (Q_pair q₂ χ₂) =
        if (q₁, χ₁) = (q₂, χ₂) then evalSigned A g (Q_pair q₁ χ₁) else 0 := by
    intro g q₁ q₂ χ₁ χ₂
    rw [hQ_eval, hQ_eval]
    by_cases hq : q₁ = q₂
    · subst hq
      have hmid :
          (u q₁ * E (χ₁ + gChar I g) * u' q₁) * (u q₁ * E (χ₂ + gChar I g) * u' q₁) =
          u q₁ * (E (χ₁ + gChar I g) * E (χ₂ + gChar I g)) * u' q₁ := by
        calc (u q₁ * E (χ₁ + gChar I g) * u' q₁) * (u q₁ * E (χ₂ + gChar I g) * u' q₁)
            = u q₁ * (E (χ₁ + gChar I g) * ((u' q₁ * u q₁) * E (χ₂ + gChar I g))) * u' q₁ := by
                simp only [Matrix.mul_assoc]
          _ = u q₁ * (E (χ₁ + gChar I g) * (1 * E (χ₂ + gChar I g))) * u' q₁ := by
                rw [prod_reverse_mul_list A hA2]
          _ = u q₁ * (E (χ₁ + gChar I g) * E (χ₂ + gChar I g)) * u' q₁ := by
                rw [Matrix.one_mul]
      rw [hmid, hE_orth]
      by_cases hχ : χ₁ = χ₂
      · subst hχ
        simp only [↓reduceIte]
        rfl
      · have hne : χ₁ + gChar I g ≠ χ₂ + gChar I g := fun h => hχ (add_right_cancel h)
        have hne_pair : (q₁, χ₁) ≠ (q₁, χ₂) := fun h => hχ (congrArg Prod.snd h)
        simp only [hne, hne_pair, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
    · have hne_pair : (q₁, χ₁) ≠ (q₂, χ₂) := fun h => hq (congrArg Prod.fst h)
      simp only [hne_pair, ↓reduceIte]
      have hmem_prod : u' q₁ * u q₂ ∈ Wspan A (rep q₁ + rep q₂) := by
        have hpar : parity ((listOfVec (rep q₁)).reverse ++ listOfVec (rep q₂)) =
            rep q₁ + rep q₂ := by
          rw [parity_append, parity_reverse, parity_listOfVec, parity_listOfVec]
        refine Submodule.subset_span
          ⟨(listOfVec (rep q₁)).reverse ++ listOfVec (rep q₂), hpar, ?_⟩
        simp [u, u', List.map_append, List.prod_append]
      have hzero : e * (u' q₁ * u q₂) * e = 0 :=
        hP_zero _ (hrep_not_mem q₁ q₂ hq) _ hmem_prod
      calc (u q₁ * E (χ₁ + gChar I g) * u' q₁) * (u q₂ * E (χ₂ + gChar I g) * u' q₂)
          = (u q₁ * (E (χ₁ + gChar I g) * e) * u' q₁) *
            (u q₂ * (e * E (χ₂ + gChar I g)) * u' q₂) := by
              rw [hE_e_right, hE_e_left]
        _ = u q₁ * E (χ₁ + gChar I g) * (e * (u' q₁ * u q₂) * e) *
            E (χ₂ + gChar I g) * u' q₂ := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero]; simp
  have hQ_conj : ∀ q χ,
      ∃ g, ∃ u_el ∈ Algebra.adjoin ℂ (Set.range A), ∃ u'_el ∈ Algebra.adjoin ℂ (Set.range A),
        u_el * u'_el = 1 ∧ u'_el * u_el = 1 ∧ evalSigned A g (Q_pair q χ) = u_el * f0 * u'_el := by
    intro q χ
    obtain ⟨g, hg⟩ := gChar_surjective I (χ + χ₀)
    refine ⟨g, u q, prod_list_mem_adjoin A _, u' q, prod_list_mem_adjoin A _,
      prod_list_mul_reverse A hA2 _, prod_reverse_mul_list A hA2 _, ?_⟩
    rw [hQ_eval, hg, ← add_assoc, dual_add_self, zero_add]
  have : Finite Q_quot := Finite.of_surjective _ (Submodule.mkQ_surjective P)
  have : Finite (Module.Dual (ZMod 2) I) :=
    Finite.of_injective (fun ψ : Module.Dual (ZMod 2) I => (ψ : I → ZMod 2)) DFunLike.coe_injective
  let : Fintype Q_quot := Fintype.ofFinite Q_quot
  let : Fintype (Module.Dual (ZMod 2) I) := Fintype.ofFinite _
  have hrank_add : Module.finrank (ZMod 2) Q_quot + Module.finrank (ZMod 2) P =
      Fintype.card ι := by
    rw [Submodule.finrank_quotient_add_finrank P, Module.finrank_pi (ZMod 2)]
  have hrank : (Fintype.card ι + 1) / 2 ≤
      Module.finrank (ZMod 2) Q_quot + Module.finrank (ZMod 2) I := by
    omega
  have hcard_le : Fintype.card (Fin (2 ^ ((Fintype.card ι + 1) / 2))) ≤
      Fintype.card (Q_quot × Module.Dual (ZMod 2) I) := by
    rw [Fintype.card_fin, Fintype.card_prod,
        fintype_card_eq_two_pow_finrank (V := Q_quot),
        fintype_card_eq_two_pow_finrank (V := Module.Dual (ZMod 2) I),
        Subspace.dual_finrank_eq, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hrank
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  refine ⟨fun k => Q_pair (emb k).1 (emb k).2, f0, hf0_mem, hE_nz, ?_, ?_⟩
  · intro g k l
    rw [hQ_orth]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : ((emb k).1, (emb k).2) ≠ ((emb l).1, (emb l).2) := by
        simpa only [Prod.mk.eta] using emb.injective.ne hkl
      simp [hkl, hne]
  · intro k
    exact hQ_conj (emb k).1 (emb k).2

theorem Q3
    (hT3 : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
      (A : ι → Matrix n n ℂ), (∀ i, (A i).IsHermitian) → (∀ i, A i * A i = 1) →
      ∀ f : Matrix n n ℂ, f ≠ 0 →
      ∃ e ∈ evenSpan A, e.IsHermitian ∧ e * e = e ∧ f * e ≠ 0 ∧
        ∀ x ∈ evenSpan A, ∃ z : ℂ, e * x * e = z • e)
    (hT4 : ∀ {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [FiniteDimensional (ZMod 2) P]
      (ω : P →ₗ[ZMod 2] P →ₗ[ZMod 2] ZMod 2), (∀ x, ω x x = 0) →
      ∃ I : Submodule (ZMod 2) P, (∀ x ∈ I, ∀ y ∈ I, ω x y = 0) ∧
        Module.finrank (ZMod 2) P ≤ 2 * Module.finrank (ZMod 2) I)
    {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) (hA2 : ∀ i, A i * A i = 1)
    (f : Matrix n n ℂ) (hf : f ≠ 0) (hfA : ∀ i, f * A i = A i * f) :
    ∃ (Q : Fin (2 ^ ((Fintype.card ι + 1) / 2)) → FreeAlgebra ℂ ι) (f0 : Matrix n n ℂ),
      f0 ∈ Algebra.adjoin ℂ (Set.range A) ∧ f * f0 ≠ 0 ∧
      (∀ g k l, evalSigned A g (Q k) * evalSigned A g (Q l) =
        if k = l then evalSigned A g (Q k) else 0) ∧
      ∀ k, ∃ g, ∃ u ∈ Algebra.adjoin ℂ (Set.range A), ∃ u' ∈ Algebra.adjoin ℂ (Set.range A),
        u * u' = 1 ∧ u' * u = 1 ∧ evalSigned A g (Q k) = u * f0 * u' := by
  let _ := hfA
  classical
  obtain ⟨e, P, t, ω, he0, _, he_idem, hfe, hP_zero, ht, hω_alt, hω_comm⟩ :=
    q3_partA hT3 A hA hA2 f hf
  obtain ⟨I, s, χ₀, hIP, hdim, hs_mem, _, hs_e, _, hE_orth, hE_nz⟩ :=
    q3_partB hT4 A f e he0 he_idem hfe P t ht ω hω_alt hω_comm
  exact q3_partC A hA2 f e P hP_zero I hIP hdim s hs_mem hs_e χ₀ hE_orth hE_nz

end Matching
