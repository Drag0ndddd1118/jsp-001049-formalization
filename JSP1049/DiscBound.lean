module

public import JSP1049.PolyArith
public import OAI.NumberTheory.Vojta.Statements
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Computable discriminant bounds and integral trace-Gram box (`JSP-001049`)

Given a primitive-element minimal polynomial code `q_L : Coeff` for a number field
`L = ℚ(β)` of degree `d`:
1. `coeffDenom q_L : ℕ` clears denominators of `q_L`, so `θ := coeffDenom q_L * β ∈ 𝓞 L`.
2. `cauchyBound q_L : ℕ` bounds `‖σ(θ)‖` for every embedding `σ : L →+* ℂ`.
3. `discBound q_L : ℕ` satisfies `|NumberField.discr L| ≤ discBound q_L`.
4. `prescribedC q_L : ℤ := -((discBound q_L : ℤ) + 1)` satisfies
   `normalizedLogDiscriminant F + (prescribedC q_L : ℝ) < 0`
   for every intermediate number field `F` with `[Algebra F L]`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta

namespace JSP1049

/-! ## 1. Computable denominator clearing, Cauchy bound, and discriminant bound -/

/-- Product of positive denominators in `q` (clears all denominators in `q.val`). -/
def coeffDenom (q : Coeff) : ℕ :=
  q.foldr (fun r acc => max 1 r.2 * acc) 1

/-- Sum of `|num|` over all terms in `q`. -/
def coeffAbsSum (q : Coeff) : ℕ :=
  q.foldr (fun r acc => r.1.natAbs + acc) 0

/-- Upper bound on `‖σ(coeffDenom q * β)‖` for all embeddings `σ : L →+* ℂ`. -/
def cauchyBound (q : Coeff) : ℕ :=
  coeffAbsSum q * coeffDenom q ^ ((coeffTrim q).length - 1) + 1

/-- Computable upper bound on `|NumberField.discr L|`. -/
def discBound (q : Coeff) : ℕ :=
  let d := (coeffTrim q).length - 1
  let M := cauchyBound q
  d.factorial * (d * M ^ (2 * d)) ^ d + 1

/-- Prescribed Vojta constant guaranteeing `log|Δ_F| / [F:ℚ] + C < 0` for all `F ⊆ L`. -/
def prescribedC (q : Coeff) : ℤ :=
  -((discBound q : ℤ) + 1)

theorem coeffDenom_pos (q : Coeff) : 1 ≤ coeffDenom q := by
  induction q with
  | nil => simp [coeffDenom]
  | cons r rs ih =>
    change 1 ≤ max 1 r.2 * coeffDenom rs
    exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 r.2)) ih

theorem cauchyBound_pos (q : Coeff) : 1 ≤ cauchyBound q := by
  unfold cauchyBound; omega

theorem discBound_pos (q : Coeff) : 1 ≤ discBound q := by
  unfold discBound; exact Nat.succ_le_succ (Nat.zero_le _)

theorem coeffDenom_dvd_mem {q : Coeff} {r : RatCode} (hr : r ∈ q) :
    max 1 r.2 ∣ coeffDenom q := by
  induction q with
  | nil => cases hr
  | cons hd tl ih =>
    change max 1 r.2 ∣ max 1 hd.2 * coeffDenom tl
    rcases List.mem_cons.mp hr with rfl | htl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih htl) _

theorem coeffDenom_int_mul {q : Coeff} {r : RatCode} (hr : r ∈ q) :
    ∃ z : ℤ, (z : ℚ) = RatCode.val r * (coeffDenom q : ℚ) := by
  obtain ⟨k, hk⟩ := coeffDenom_dvd_mem hr
  by_cases hr2 : r.2 = 0
  · refine ⟨0, ?_⟩
    simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, hr2]
  · have hmax : max 1 r.2 = r.2 := max_eq_right (Nat.one_le_iff_ne_zero.mpr hr2)
    rw [hmax] at hk
    refine ⟨r.1 * (k : ℤ), ?_⟩
    rw [hk]
    simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat,
      Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hne : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr2
    field_simp [hne]

private theorem coeff_val_coeff_mem (xs : Coeff) (j : ℕ) :
    (Coeff.val xs).coeff j = 0 ∨ ∃ r ∈ xs, (Coeff.val xs).coeff j = RatCode.val r := by
  induction xs generalizing j with
  | nil => left; simp [Coeff.val_nil]
  | cons r rs ih =>
    cases j with
    | zero =>
      right
      refine ⟨r, by simp, ?_⟩
      simp [Coeff.val_cons, Polynomial.coeff_add, Polynomial.coeff_C]
    | succ j =>
      rw [Coeff.val_cons, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right (Nat.succ_ne_zero j), zero_add, mul_comm Polynomial.X,
        Polynomial.coeff_mul_X]
      rcases ih j with h0 | ⟨s, hs, hcs⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, by simp [hs], hcs⟩

private theorem coeffAbsSum_bound (xs : Coeff) :
    (∑ j ∈ Finset.range xs.length, |(Coeff.val xs).coeff j|) ≤ (coeffAbsSum xs : ℚ) := by
  induction xs with
  | nil => simp [Coeff.val_nil, coeffAbsSum]
  | cons r rs ih =>
    rw [List.length_cons, Finset.sum_range_succ', Coeff.val_cons,
      Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_left rfl,
      Polynomial.coeff_X_mul_zero, add_zero]
    have htail : ∑ j ∈ Finset.range rs.length,
        |(Polynomial.C (RatCode.val r) + Polynomial.X * Coeff.val rs).coeff (j + 1)| =
        ∑ j ∈ Finset.range rs.length, |(Coeff.val rs).coeff j| := by
      apply Finset.sum_congr rfl; intro j _
      simp [mul_comm Polynomial.X, Polynomial.coeff_mul_X]
    rw [htail]
    have hr_le : |RatCode.val r| ≤ (r.1.natAbs : ℚ) := by
      by_cases hr2 : r.2 = 0
      · simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, hr2]
      · simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat,
          abs_div, Nat.abs_cast]
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr2))]
        calc |(r.1 : ℚ)| = (r.1.natAbs : ℚ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ = (r.1.natAbs : ℚ) * 1 := (mul_one _).symm
          _ ≤ (r.1.natAbs : ℚ) * (r.2 : ℚ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr2)
                (Nat.cast_nonneg _)
    change ∑ j ∈ Finset.range rs.length, |(Coeff.val rs).coeff j| + |RatCode.val r| ≤
      ((r.1.natAbs + coeffAbsSum rs : ℕ) : ℚ)
    push_cast
    linarith

private theorem coeffTrim_length_le (q : Coeff) : (coeffTrim q).length ≤ q.length := by
  induction q with
  | nil => simp [coeffTrim]
  | cons r rs ih =>
    rw [coeffTrim_cons]
    unfold coeffTrimStep
    cases h : coeffTrim rs with
    | nil =>
      rw [h] at ih
      by_cases hz : ratIsZero r = true <;> simp [hz]
    | cons hd tl =>
      rw [h] at ih
      simp only [List.length_cons] at ih ⊢
      omega

/-- Helper: if `q` represents `β ∈ L`, then `(coeffTrim q).length - 1 = Module.finrank ℚ L`. -/
theorem coeffTrim_deg_eq_finrank {L : Type} [Field L] [NumberField L]
    {q : Coeff} {β : L} (hq : q.Represents β) :
    (coeffTrim q).length - 1 = Module.finrank ℚ L := by
  have hqne : Coeff.val q ≠ 0 := by
    rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) β)
  have h1 := coeffTrim_length_eq_natDegree_succ hqne
  rw [hq.1] at h1
  have hdeg : (minpoly ℚ β).natDegree = Module.finrank ℚ L := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) β), hq.2]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  omega

/-- If `q` represents `β ∈ L`, then `coeffDenom q * β` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_coeffDenom_mul {L : Type} [Field L] [NumberField L]
    {q : Coeff} {β : L} (hq : q.Represents β) :
    IsIntegral ℤ ((coeffDenom q : L) * β) := by
  let c : ℕ := coeffDenom q
  set d := (minpoly ℚ β).natDegree
  have hmon : (minpoly ℚ β).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) β)
  have hcoeff_int : ∀ j < d, ∃ z : ℤ, (z : ℚ) = (minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j) := by
    intro j hj
    rw [← hq.1]
    rcases coeff_val_coeff_mem q j with h0 | ⟨r, hr, hcr⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨z, hz⟩ := coeffDenom_int_mul hr
      have hpow : d - j = (d - j - 1) + 1 := by omega
      refine ⟨z * (c : ℤ) ^ (d - j - 1), ?_⟩
      rw [hcr, hpow, pow_succ']
      push_cast
      rw [hz]
      ring
  choose z hz using fun j : Fin d => hcoeff_int j.val j.isLt
  let P : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (z j) * Polynomial.X ^ j.val
  have hP_monic : P.Monic := by
    apply Polynomial.monic_X_pow_add
    have hdeg_sum : ∀ s : Finset (Fin d),
        (∑ j ∈ s, Polynomial.C (z j) * Polynomial.X ^ j.val).degree < (d : WithBot ℕ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ih)
        calc (Polynomial.C (z a) * Polynomial.X ^ a.val).degree
            ≤ (Polynomial.C (z a)).degree + (Polynomial.X ^ a.val : Polynomial ℤ).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (a.val : WithBot ℕ) :=
              add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le a.val)
          _ = (a.val : WithBot ℕ) := zero_add _
          _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr a.isLt
    exact hdeg_sum Finset.univ
  have hP_eval : Polynomial.aeval ((c : L) * β) P = 0 := by
    have hscale : Polynomial.aeval ((c : L) * β) P =
        (c : L) ^ d * Polynomial.aeval β (minpoly ℚ β) := by
      rw [show P = Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (z j) * Polynomial.X ^ j.val from rfl,
        map_add, map_pow, Polynomial.aeval_X, map_sum,
        Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
        one_smul, mul_add, add_comm _ ((c : L) ^ d * β ^ d)]
      congr 1
      · rw [mul_pow]
      · rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_pow]
        have hzj : (z j : L) = algebraMap ℚ L ((minpoly ℚ β).coeff j.val * (c : ℚ) ^ (d - j.val)) := by
          have := congrArg (algebraMap ℚ L) (hz j)
          simpa using this
        rw [show (algebraMap ℤ L) (z j) = (z j : L) from map_intCast _ _, hzj,
          map_mul, map_pow, map_natCast, Algebra.smul_def]
        have hpow : (c : L) ^ d = (c : L) ^ (d - j.val) * (c : L) ^ j.val := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.isLt)]
        rw [hpow]; ring
    rw [hscale, minpoly.aeval, mul_zero]
  exact ⟨P, hP_monic, by simpa [Polynomial.aeval_def] using hP_eval⟩

/-! ## 2. Cauchy bound on all complex embeddings of `θ = coeffDenom q * β` -/

theorem abs_embedding_le_cauchyBound {L : Type} [Field L] [NumberField L]
    {q : Coeff} {β : L} (hq : q.Represents β) (σ : L →+* ℂ) :
    ‖σ ((coeffDenom q : L) * β)‖ ≤ (cauchyBound q : ℝ) := by
  let c : ℕ := coeffDenom q
  set d := (minpoly ℚ β).natDegree
  have hlen : (coeffTrim q).length - 1 = d := by
    have hqne : Coeff.val q ≠ 0 := by
      rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) β)
    have := coeffTrim_length_eq_natDegree_succ hqne
    rw [hq.1] at this; omega
  set x : ℂ := σ ((c : L) * β)
  by_cases hx : ‖x‖ ≤ 1
  · exact hx.trans (by exact_mod_cast cauchyBound_pos q)
  · push Not at hx
    have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    have hmon : (minpoly ℚ β).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) β)
    have hsum0 : x ^ d + ∑ j ∈ Finset.range d,
        σ (algebraMap ℚ L ((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j))) * x ^ j = 0 := by
      have hmin0 : σ (Polynomial.aeval β (minpoly ℚ β)) = 0 := by
        rw [minpoly.aeval, map_zero]
      have hmul : (σ (c : L)) ^ d * σ (Polynomial.aeval β (minpoly ℚ β)) = 0 := by
        rw [hmin0, mul_zero]
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
        one_smul, map_add, map_sum, mul_add] at hmul
      rw [← hmul, add_comm ((σ (c : L)) ^ d * _)]; congr 1
      · simp [x, map_mul, mul_pow, d]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        have hjl : j ≤ d := le_of_lt (Finset.mem_range.mp hj)
        have hpow : (c : ℂ) ^ d = (c : ℂ) ^ (d - j) * (c : ℂ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjl]
        simp only [x, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_pow]
        rw [hpow]
        have hq_eq : σ (algebraMap ℚ L ((minpoly ℚ β).coeff j)) =
            (((minpoly ℚ β).coeff j : ℚ) : ℂ) :=
          RingHom.congr_fun (Subsingleton.elim (σ.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ)) _
        rw [hq_eq]; ring
    have hxd : x ^ d = -∑ j ∈ Finset.range d,
        σ (algebraMap ℚ L ((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j))) * x ^ j :=
      eq_neg_of_add_eq_zero_left hsum0
    have hnorm : ‖x‖ ^ d ≤ ∑ j ∈ Finset.range d,
        ((|(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℚ) : ℝ) * ‖x‖ ^ j := by
      calc ‖x‖ ^ d = ‖x ^ d‖ := (norm_pow x d).symm
        _ = ‖∑ j ∈ Finset.range d,
              σ (algebraMap ℚ L ((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j))) * x ^ j‖ := by
              rw [hxd, norm_neg]
        _ ≤ ∑ j ∈ Finset.range d,
              ‖σ (algebraMap ℚ L ((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j))) * x ^ j‖ :=
              norm_sum_le _ _
        _ = ∑ j ∈ Finset.range d,
              ((|(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℚ) : ℝ) * ‖x‖ ^ j := by
              apply Finset.sum_congr rfl; intro j _
              rw [norm_mul, norm_pow]
              congr 1
              have hq_eq : σ (algebraMap ℚ L ((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j))) =
                  (((minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j) : ℚ) : ℂ) :=
                RingHom.congr_fun (Subsingleton.elim (σ.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ)) _
              rw [hq_eq, Complex.norm_ratCast]
              simp [abs_mul, abs_pow]
    have hsum_le : (∑ j ∈ Finset.range d, |(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℝ) ≤
        (cauchyBound q : ℝ) := by
      have hd_le_len : d ≤ q.length := by
        have hqne : Coeff.val q ≠ 0 := by
          rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) β)
        have h1 := coeffTrim_length_eq_natDegree_succ hqne
        have h2 := coeffTrim_length_le q
        rw [hq.1] at h1; omega
      have hq_le : ∑ j ∈ Finset.range d, |(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| ≤
          (cauchyBound q : ℚ) := by
        calc ∑ j ∈ Finset.range d, |(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)|
            ≤ ∑ j ∈ Finset.range d, |(minpoly ℚ β).coeff j| * (c : ℚ) ^ d := by
              apply Finset.sum_le_sum; intro j _
              rw [abs_mul, abs_pow, Nat.abs_cast]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact pow_le_pow_right₀ (by exact_mod_cast coeffDenom_pos q) (Nat.sub_le d j)
          _ = (∑ j ∈ Finset.range d, |(minpoly ℚ β).coeff j|) * (c : ℚ) ^ d :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ j ∈ Finset.range q.length, |(Coeff.val q).coeff j|) * (c : ℚ) ^ d := by
              rw [← hq.1]
              exact mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd_le_len)
                  (fun _ _ _ => abs_nonneg _))
                (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ (coeffAbsSum q : ℚ) * (c : ℚ) ^ d :=
              mul_le_mul_of_nonneg_right (coeffAbsSum_bound q) (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ (cauchyBound q : ℚ) := by
              unfold cauchyBound; rw [hlen]; push_cast; linarith
      exact_mod_cast hq_le
    have hd_pos : 1 ≤ d :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) β)
    have hstep_d : ‖x‖ ^ d ≤ (cauchyBound q : ℝ) * ‖x‖ ^ (d - 1) := by
      calc ‖x‖ ^ d ≤ ∑ j ∈ Finset.range d,
              ((|(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℚ) : ℝ) * ‖x‖ ^ j := hnorm
        _ ≤ ∑ j ∈ Finset.range d,
              ((|(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℚ) : ℝ) * ‖x‖ ^ (d - 1) := by
            apply Finset.sum_le_sum; intro j hj
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ hx.le (by have := Finset.mem_range.mp hj; omega)
        _ = (∑ j ∈ Finset.range d,
              ((|(minpoly ℚ β).coeff j * (c : ℚ) ^ (d - j)| : ℚ) : ℝ)) * ‖x‖ ^ (d - 1) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (cauchyBound q : ℝ) * ‖x‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (by simpa using hsum_le) (pow_nonneg hpos.le _)
    have hpow_d : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [hpow_d] at hstep_d
    exact le_of_mul_le_mul_right hstep_d (pow_pos hpos _)

/-! ## 3. Discriminant bound and `normalizedLogDiscriminant` dominance -/

/-- For any intermediate number field `F` inside `L`,
`normalizedLogDiscriminant F ≤ Real.log |NumberField.discr L|`. -/
theorem normalizedLogDiscriminant_le_of_algebra
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    normalizedLogDiscriminant F ≤ Real.log |NumberField.discr L| := by
  unfold normalizedLogDiscriminant
  have hdvd : NumberField.discr F ∣ NumberField.discr L := NumberField.discr_dvd_discr F L
  have hneL : (NumberField.discr L : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero L
  have hneF : (NumberField.discr F : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F
  have hle_abs : |NumberField.discr F| ≤ |NumberField.discr L| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
      (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hlog_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by
      have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this)
  have hlog_le : Real.log |(NumberField.discr F : ℝ)| ≤ Real.log |(NumberField.discr L : ℝ)| :=
    Real.log_le_log (abs_pos.mpr hneF) (by exact_mod_cast hle_abs)
  have hdeg : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  calc Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)
      ≤ Real.log |(NumberField.discr F : ℝ)| / 1 :=
        div_le_div_of_nonneg_left hlog_nn zero_lt_one hdeg
    _ = Real.log |(NumberField.discr F : ℝ)| := div_one _
    _ ≤ Real.log |(NumberField.discr L : ℝ)| := hlog_le

/-- Bound on `|Algebra.discr ℚ (1, θ, ..., θ^{d-1})|` for `θ = coeffDenom q * β`. -/
theorem abs_discr_power_le {L : Type} [Field L] [NumberField L]
    {q : Coeff} {β : L} (hq : q.Represents β) :
    let d := Module.finrank ℚ L
    let θ : L := (coeffDenom q : L) * β
    |(Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) : ℝ)| ≤ (discBound q : ℝ) := by
  intro d θ
  have hlen : (coeffTrim q).length - 1 = d := coeffTrim_deg_eq_finrank hq
  have htrace_le : ∀ i j : Fin d,
      |(Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℝ)| ≤ (d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) := by
    intro i j
    have htr : ((Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℚ) : ℂ) =
        ∑ σ : L →ₐ[ℚ] ℂ, σ (θ ^ i.val * θ ^ j.val) :=
      trace_eq_sum_embeddings (K := ℚ) ℂ (x := θ ^ i.val * θ ^ j.val)
    calc |(Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℝ)|
        = ‖((Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℚ) : ℂ)‖ := by
          rw [Complex.norm_ratCast]
      _ = ‖∑ σ : L →ₐ[ℚ] ℂ, σ (θ ^ i.val * θ ^ j.val)‖ := by rw [htr]
      _ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (θ ^ i.val * θ ^ j.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, (cauchyBound q : ℝ) ^ (2 * d) := by
          apply Finset.sum_le_sum; intro σ _
          rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, ← pow_add]
          calc ‖σ θ‖ ^ (i.val + j.val)
              ≤ (cauchyBound q : ℝ) ^ (i.val + j.val) :=
                pow_le_pow_left₀ (norm_nonneg _) (abs_embedding_le_cauchyBound hq σ.toRingHom) _
            _ ≤ (cauchyBound q : ℝ) ^ (2 * d) :=
                pow_le_pow_right₀ (by exact_mod_cast cauchyBound_pos q) (by omega)
      _ = (d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) := by
          rw [Finset.sum_const, Finset.card_univ,
            AlgHom.card ℚ L ℂ, nsmul_eq_mul]
  let T : Matrix (Fin d) (Fin d) ℝ :=
    fun i j => (Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℝ)
  have hdet_eq : ((Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) : ℚ) : ℝ) = T.det := by
    rw [Algebra.discr_def, Rat.cast_det]
    rfl
  rw [hdet_eq, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, T (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, T (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d)) ^ d := by
        apply Finset.sum_le_sum; intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul,
          show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
          one_mul, Finset.abs_prod]
        calc ∏ i : Fin d, |T (σ i) i|
            ≤ ∏ _i : Fin d, ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d)) := by
              gcongr with i _
              exact htrace_le (σ i) i
          _ = ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d)) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (d.factorial : ℝ) * ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d)) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (discBound q : ℝ) := by
        unfold discBound; rw [hlen]; push_cast; linarith

/-- Main discriminant dominance theorem: `normalizedLogDiscriminant F + prescribedC q < 0`
for every subfield `F` of `L = ℚ(β)`. -/
theorem normalizedLogDiscriminant_add_prescribedC_neg
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {q : Coeff} {β : L} (hq : q.Represents β) :
    normalizedLogDiscriminant F + (prescribedC q : ℝ) < 0 := by
  let d := Module.finrank ℚ L
  let θ : L := (coeffDenom q : L) * β
  have hθ_int : IsIntegral ℤ θ := isIntegral_coeffDenom_mul hq
  let θO : NumberField.RingOfIntegers L := ⟨θ, hθ_int⟩
  let bO := NumberField.RingOfIntegers.basis L
  let eIdx := Fintype.equivFinOfCardEq (α := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers L)) (n := d) (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank])
  let P : Matrix (Fin d) (Fin d) ℤ := fun j i =>
    bO.repr (θO ^ j.val) (eIdx.symm i)
  let P_Q : Matrix (Fin d) (Fin d) ℚ := P.map (Int.castRingHom ℚ)
  have hmul : (fun j : Fin d => θ ^ j.val) =
      (P_Q.map (algebraMap ℚ L)).mulVec (fun i => (NumberField.integralBasis L (eIdx.symm i) : L)) := by
    funext j
    have hsum := bO.sum_repr (θO ^ j.val)
    have hval := congrArg (algebraMap (NumberField.RingOfIntegers L) L) hsum
    rw [map_sum] at hval
    have hθ_pow : (algebraMap (NumberField.RingOfIntegers L) L) (θO ^ j.val) = θ ^ j.val := by
      rw [map_pow]; rfl
    rw [← hθ_pow, ← hval, Matrix.mulVec, dotProduct]
    exact (Fintype.sum_equiv eIdx
      (fun i => (algebraMap (NumberField.RingOfIntegers L) L) ((bO.repr (θO ^ j.val) i) • bO i))
      (fun i => (P_Q.map (algebraMap ℚ L) j i) * (NumberField.integralBasis L (eIdx.symm i) : L))
      fun i => by
        rw [zsmul_eq_mul, map_mul, map_intCast, NumberField.integralBasis_apply, Equiv.symm_apply_apply]
        congr 1
        change ((bO.repr (θO ^ j.val) i : ℤ) : L) = (algebraMap ℚ L) ((P j (eIdx i) : ℤ) : ℚ)
        rw [map_intCast]; simp [P])
  have hdisc_mul : Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) =
      (P.det : ℚ) ^ 2 * Algebra.discr ℚ (fun i => (NumberField.integralBasis L (eIdx.symm i) : L)) := by
    rw [hmul, Algebra.discr_of_matrix_mulVec]
    have hdetQ : P_Q.det = (P.det : ℚ) := by
      simpa [P_Q] using ((Int.castRingHom ℚ).map_det P).symm
    rw [hdetQ]
  have hdet_ne : P.det ≠ 0 := by
    intro h0
    have hdisc0 : Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) = 0 := by
      rw [hdisc_mul, h0, Int.cast_zero, zero_pow two_ne_zero, zero_mul]
    have hmin_deg : (minpoly ℚ β).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) β), hq.2]
      exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    have hli : LinearIndependent ℚ (fun j : Fin d => θ ^ j.val) := by
      rw [Fintype.linearIndependent_iff]
      intro cs hcs
      have hc_ne : (coeffDenom q : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (coeffDenom_pos q)).ne'
      let p : Polynomial ℚ :=
        ∑ j : Fin d, Polynomial.monomial j.val (cs j * (coeffDenom q : ℚ) ^ j.val)
      have hp0 : Polynomial.aeval β p = 0 := by
        rw [map_sum, ← hcs]
        apply Finset.sum_congr rfl; intro j _
        rw [Polynomial.aeval_monomial, mul_pow, Algebra.smul_def, map_mul, map_pow, map_natCast]
        ring
      have hp_eq0 : p = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ β hp0) hne
        have hlt : p.natDegree < d := by
          have haux : ∀ s : Finset (Fin d),
              (∑ j ∈ s, Polynomial.monomial j.val (cs j * (coeffDenom q : ℚ) ^ j.val)).natDegree < d := by
            intro s
            induction s using Finset.cons_induction with
            | empty => exact Module.finrank_pos (R := ℚ) (M := L)
            | cons a s ha ih =>
              rw [Finset.sum_cons]
              exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
                (max_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) a.isLt) ih)
          exact haux Finset.univ
        omega
      intro j
      have := congrArg (fun f : Polynomial ℚ => f.coeff j.val) hp_eq0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Fin.val_eq_val, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Polynomial.coeff_zero, mul_eq_zero, pow_eq_zero_iff', hc_ne, false_and, or_false] at this
      exact this
    let bθ := Module.Basis.mk hli
      (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin])).ge
    exact (Algebra.discr_not_zero_of_basis ℚ bθ) (by simpa [bθ] using hdisc0)
  have hdiscr_le : |(NumberField.discr L : ℝ)| ≤ (discBound q : ℝ) := by
    have hperm : Algebra.discr ℚ (fun i => (NumberField.integralBasis L (eIdx.symm i) : L)) =
        (NumberField.discr L : ℚ) := by
      rw [NumberField.coe_discr]
      exact Algebra.discr_reindex ℚ (NumberField.integralBasis L) eIdx
    have hsq_ge : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hdet_ne
      have : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [sq_abs P.det]
      exact_mod_cast this
    calc |(NumberField.discr L : ℝ)|
        = 1 * |(NumberField.discr L : ℝ)| := (one_mul _).symm
      _ ≤ (P.det : ℝ) ^ 2 * |(NumberField.discr L : ℝ)| :=
          mul_le_mul_of_nonneg_right hsq_ge (abs_nonneg _)
      _ = |((Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) : ℚ) : ℝ)| := by
          rw [hdisc_mul, hperm, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul,
            abs_of_nonneg (sq_nonneg (P.det : ℝ))]
          push_cast; rfl
      _ ≤ (discBound q : ℝ) := abs_discr_power_le hq
  have hlog_le : Real.log |(NumberField.discr L : ℝ)| ≤ (discBound q : ℝ) := by
    have hpos : 0 < |(NumberField.discr L : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero L)
    calc Real.log |(NumberField.discr L : ℝ)|
        ≤ |(NumberField.discr L : ℝ)| - 1 := Real.log_le_sub_one_of_pos hpos
      _ ≤ (discBound q : ℝ) := by linarith
  have hF_le := normalizedLogDiscriminant_le_of_algebra F L
  unfold prescribedC
  push_cast
  linarith

/-! ## 3b. Trace-Gram adjugate integrality & coefficient box (for `RootBox`) -/

/-- Any algebraic integer `y ∈ 𝓞 L` bounded by `B_y` under all complex embeddings
can be written as `(D_fac : L) * y = ∑ j : Fin d, (ns j : L) * θ ^ j` with explicit
integer coefficients `ns : Fin d → ℤ` bounded by `coeffBoxBound q B_y`. -/
def coeffBoxBound (q : Coeff) (B_y : ℕ) : ℕ :=
  let d := (coeffTrim q).length - 1
  let M := cauchyBound q
  (discBound q).factorial * d * d.factorial * (d * M ^ (2 * d) + 1) ^ d * (d * B_y * M ^ d)

theorem traceGram_adjugate_integral {L : Type} [Field L] [NumberField L]
    {q : Coeff} {β : L} (hq : q.Represents β)
    {y : L} (hy_int : IsIntegral ℤ y) (B_y : ℕ)
    (hy_bdd : ∀ σ : L →+* ℂ, ‖σ y‖ ≤ (B_y : ℝ)) :
    let d := Module.finrank ℚ L
    let θ : L := (coeffDenom q : L) * β
    ∃ ns : Fin d → ℤ,
      ((discBound q).factorial : L) * y = ∑ j : Fin d, (ns j : L) * θ ^ j.val ∧
      ∀ j : Fin d, (ns j).natAbs ≤ coeffBoxBound q B_y := by
  intro d θ
  have hlen : (coeffTrim q).length - 1 = d := coeffTrim_deg_eq_finrank hq
  have hθ_int : IsIntegral ℤ θ := isIntegral_coeffDenom_mul hq
  let θO : NumberField.RingOfIntegers L := ⟨θ, hθ_int⟩
  let yO : NumberField.RingOfIntegers L := ⟨y, hy_int⟩
  -- Power basis `1, θ, ..., θ^{d-1}` is a `ℚ`-basis of `L`.
  have hli : LinearIndependent ℚ (fun j : Fin d => θ ^ j.val) := by
    have hmin_deg : (minpoly ℚ β).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) β), hq.2]
      exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    rw [Fintype.linearIndependent_iff]
    intro cs hcs
    have hc_ne : (coeffDenom q : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (coeffDenom_pos q)).ne'
    let p : Polynomial ℚ :=
      ∑ j : Fin d, Polynomial.monomial j.val (cs j * (coeffDenom q : ℚ) ^ j.val)
    have hp0 : Polynomial.aeval β p = 0 := by
      rw [map_sum, ← hcs]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.aeval_monomial, mul_pow, Algebra.smul_def, map_mul, map_pow, map_natCast]
      ring
    have hp_eq0 : p = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ β hp0) hne
      have hlt : p.natDegree < d := by
        have haux : ∀ s : Finset (Fin d),
            (∑ j ∈ s, Polynomial.monomial j.val (cs j * (coeffDenom q : ℚ) ^ j.val)).natDegree < d := by
          intro s
          induction s using Finset.cons_induction with
          | empty => exact Module.finrank_pos (R := ℚ) (M := L)
          | cons a s ha ih =>
            rw [Finset.sum_cons]
            exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
              (max_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) a.isLt) ih)
        exact haux Finset.univ
      omega
    intro j
    have := congrArg (fun f : Polynomial ℚ => f.coeff j.val) hp_eq0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Fin.val_eq_val, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Polynomial.coeff_zero, mul_eq_zero, pow_eq_zero_iff', hc_ne, false_and, or_false] at this
    exact this
  let bθ : Module.Basis (Fin d) ℚ L := Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin])).ge
  let r : Fin d → ℚ := fun j => bθ.repr y j
  have hy_repr : y = ∑ j : Fin d, (r j) • θ ^ j.val := by
    have := bθ.sum_repr y
    simpa [bθ, r] using this.symm
  -- Integer trace-Gram matrix `A` and trace vector `t`.
  let A : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    Algebra.trace ℤ (NumberField.RingOfIntegers L) (θO ^ i.val * θO ^ j.val)
  let t : Fin d → ℤ := fun i =>
    Algebra.trace ℤ (NumberField.RingOfIntegers L) (yO * θO ^ i.val)
  have hA_loc : ∀ i j : Fin d, (A i j : ℚ) = Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) := by
    intro i j
    have := Algebra.trace_localization (R := ℤ) (Rₘ := ℚ) (S := NumberField.RingOfIntegers L)
      (Sₘ := L) (nonZeroDivisors ℤ) (θO ^ i.val * θO ^ j.val)
    change (algebraMap ℤ ℚ (A i j)) = Algebra.trace ℚ L (algebraMap (NumberField.RingOfIntegers L) L (θO ^ i.val * θO ^ j.val))
    simpa [A, θO] using this.symm
  have ht_loc : ∀ i : Fin d, (t i : ℚ) = Algebra.trace ℚ L (y * θ ^ i.val) := by
    intro i
    have := Algebra.trace_localization (R := ℤ) (Rₘ := ℚ) (S := NumberField.RingOfIntegers L)
      (Sₘ := L) (nonZeroDivisors ℤ) (yO * θO ^ i.val)
    change (algebraMap ℤ ℚ (t i)) = Algebra.trace ℚ L (algebraMap (NumberField.RingOfIntegers L) L (yO * θO ^ i.val))
    simpa [t, yO, θO] using this.symm
  have hAr : (A.map (Int.castRingHom ℚ)).mulVec r = fun i => (t i : ℚ) := by
    funext i
    rw [Matrix.mulVec, dotProduct, ht_loc i]
    conv_rhs => rw [hy_repr]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Matrix.map_apply]
    change (A i j : ℚ) * r j = _
    rw [hA_loc i j, mul_comm (θ ^ j.val), mul_comm (r j)]
  have hadj0 := congrArg (fun v => (A.adjugate.map (Int.castRingHom ℚ)).mulVec v) hAr
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.adjugate_mul] at hadj0
  have hadj : (A.det : ℚ) • r = (A.adjugate.map (Int.castRingHom ℚ)).mulVec (fun i => (t i : ℚ)) := by
    rw [← hadj0]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdet_eq : (A.det : ℚ) = Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) := by
    rw [Algebra.discr_def]
    have hAQ : A.map (Int.castRingHom ℚ) = Algebra.traceMatrix ℚ (fun j : Fin d => θ ^ j.val) := by
      ext i j; simp [hA_loc]
    rw [← hAQ]
    exact ((Int.castRingHom ℚ).map_det A)
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have : Algebra.discr ℚ (fun j : Fin d => θ ^ j.val) = 0 := by rw [← hdet_eq, h0, Int.cast_zero]
    exact (Algebra.discr_not_zero_of_basis ℚ bθ) (by simpa [bθ] using this)
  have hdet_le : A.det.natAbs ≤ discBound q := by
    have h1 : (A.det.natAbs : ℝ) ≤ (discBound q : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Rat.cast_intCast, hdet_eq]
      exact abs_discr_power_le hq
    exact_mod_cast h1
  have hdet_dvd : A.det ∣ ((discBound q).factorial : ℤ) := by
    have hpos_abs : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet_ne
    have hdvd_nat : A.det.natAbs ∣ (discBound q).factorial :=
      Nat.dvd_factorial hpos_abs hdet_le
    exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hdvd_nat)
  obtain ⟨k, hk⟩ := hdet_dvd
  let ns : Fin d → ℤ := fun j => k * (A.adjugate.mulVec t) j
  refine ⟨ns, ?_, ?_⟩
  · have hr_eq : ∀ j : Fin d, (A.det : ℚ) * r j = ((A.adjugate.mulVec t) j : ℚ) := by
      intro j
      have hj := congrFun hadj j
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hj
    have hns_eq : ∀ j : Fin d, (ns j : ℚ) = ((discBound q).factorial : ℚ) * r j := by
      intro j
      calc (ns j : ℚ) = (k : ℚ) * ((A.adjugate.mulVec t) j : ℚ) := by simp [ns]
        _ = (k : ℚ) * ((A.det : ℚ) * r j) := by rw [hr_eq j]
        _ = ((A.det * k : ℤ) : ℚ) * r j := by push_cast; ring
        _ = ((discBound q).factorial : ℚ) * r j := by rw [← hk]; push_cast; rfl
    calc ((discBound q).factorial : L) * y
        = ∑ j : Fin d, (((discBound q).factorial : ℚ) * r j) • θ ^ j.val := by
          conv_lhs => rw [hy_repr]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
      _ = ∑ j : Fin d, (ns j : L) * θ ^ j.val := by
          apply Finset.sum_congr rfl; intro j _
          rw [← hns_eq j, Algebra.smul_def, map_intCast]
  · -- Explicit bound on `(ns j).natAbs`.
    have hk_le : k.natAbs ≤ (discBound q).factorial := by
      have hk_dvd : k ∣ ((discBound q).factorial : ℤ) := ⟨A.det, by linarith⟩
      have hpos : (0 : ℕ) < (discBound q).factorial := Nat.factorial_pos _
      exact Int.le_of_dvd (by exact_mod_cast hpos) (Int.natAbs_dvd.mpr hk_dvd) |>
        fun h => by exact_mod_cast h
    have hA_entry : ∀ i j : Fin d, (A i j).natAbs ≤ d * cauchyBound q ^ (2 * d) := by
      intro i j
      have htr : ((Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℚ) : ℂ) =
          ∑ σ : L →ₐ[ℚ] ℂ, σ (θ ^ i.val * θ ^ j.val) :=
        trace_eq_sum_embeddings (K := ℚ) ℂ (x := θ ^ i.val * θ ^ j.val)
      have hle : ((A i j).natAbs : ℝ) ≤ (d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Rat.cast_intCast, hA_loc i j]
        calc |(Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℝ)|
            = ‖((Algebra.trace ℚ L (θ ^ i.val * θ ^ j.val) : ℚ) : ℂ)‖ := by
              rw [Complex.norm_ratCast]
          _ = ‖∑ σ : L →ₐ[ℚ] ℂ, σ (θ ^ i.val * θ ^ j.val)‖ := by rw [htr]
          _ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (θ ^ i.val * θ ^ j.val)‖ := norm_sum_le _ _
          _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, (cauchyBound q : ℝ) ^ (2 * d) := by
              apply Finset.sum_le_sum; intro σ _
              rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, ← pow_add]
              calc ‖σ θ‖ ^ (i.val + j.val)
                  ≤ (cauchyBound q : ℝ) ^ (i.val + j.val) :=
                    pow_le_pow_left₀ (norm_nonneg _) (abs_embedding_le_cauchyBound hq σ.toRingHom) _
                _ ≤ (cauchyBound q : ℝ) ^ (2 * d) :=
                    pow_le_pow_right₀ (by exact_mod_cast cauchyBound_pos q) (by omega)
          _ = (d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) := by
              rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ L ℂ, nsmul_eq_mul]
      exact_mod_cast hle
    have ht_entry : ∀ i : Fin d, (t i).natAbs ≤ d * B_y * cauchyBound q ^ d := by
      intro i
      have htr : ((Algebra.trace ℚ L (y * θ ^ i.val) : ℚ) : ℂ) =
          ∑ σ : L →ₐ[ℚ] ℂ, σ (y * θ ^ i.val) :=
        trace_eq_sum_embeddings (K := ℚ) ℂ (x := y * θ ^ i.val)
      have hle : ((t i).natAbs : ℝ) ≤ (d : ℝ) * (B_y : ℝ) * (cauchyBound q : ℝ) ^ d := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Rat.cast_intCast, ht_loc i]
        calc |(Algebra.trace ℚ L (y * θ ^ i.val) : ℝ)|
            = ‖((Algebra.trace ℚ L (y * θ ^ i.val) : ℚ) : ℂ)‖ := by rw [Complex.norm_ratCast]
          _ = ‖∑ σ : L →ₐ[ℚ] ℂ, σ (y * θ ^ i.val)‖ := by rw [htr]
          _ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (y * θ ^ i.val)‖ := norm_sum_le _ _
          _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, (B_y : ℝ) * (cauchyBound q : ℝ) ^ d := by
              apply Finset.sum_le_sum; intro σ _
              rw [map_mul, map_pow, norm_mul, norm_pow]
              have hy1 : ‖σ y‖ ≤ (B_y : ℝ) := hy_bdd σ.toRingHom
              have hθ1 : ‖σ θ‖ ^ i.val ≤ (cauchyBound q : ℝ) ^ d :=
                calc ‖σ θ‖ ^ i.val
                    ≤ (cauchyBound q : ℝ) ^ i.val :=
                      pow_le_pow_left₀ (norm_nonneg _) (abs_embedding_le_cauchyBound hq σ.toRingHom) _
                  _ ≤ (cauchyBound q : ℝ) ^ d :=
                      pow_le_pow_right₀ (by exact_mod_cast cauchyBound_pos q) i.isLt.le
              exact mul_le_mul hy1 hθ1 (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
          _ = (d : ℝ) * ((B_y : ℝ) * (cauchyBound q : ℝ) ^ d) := by
              rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ L ℂ, nsmul_eq_mul]
          _ = (d : ℝ) * (B_y : ℝ) * (cauchyBound q : ℝ) ^ d := by ring
      exact_mod_cast hle
    have hadj_entry : ∀ j i : Fin d,
        (A.adjugate j i).natAbs ≤ d.factorial * (d * cauchyBound q ^ (2 * d) + 1) ^ d := by
      intro j i
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      have hcr : ∀ σ : Equiv.Perm (Fin d), ∀ r : Fin d,
          (A.updateRow i (Pi.single j 1) (σ r) r).natAbs ≤ d * cauchyBound q ^ (2 * d) + 1 := by
        intro σ r
        by_cases hr : σ r = i
        · simp only [Matrix.updateRow_apply, hr, ↓reduceIte, Pi.single_apply]
          split <;> omega
        · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
          exact le_trans (hA_entry (σ r) r) (Nat.le_add_right _ _)
      have hnat : (∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ r : Fin d, A.updateRow i (Pi.single j 1) (σ r) r).natAbs ≤
          d.factorial * (d * cauchyBound q ^ (2 * d) + 1) ^ d := by
        have hreal : ((∑ σ : Equiv.Perm (Fin d),
            Equiv.Perm.sign σ • ∏ r : Fin d, A.updateRow i (Pi.single j 1) (σ r) r).natAbs : ℝ) ≤
            (d.factorial : ℝ) * ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d := by
          rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sum]
          calc |∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ • ∏ r : Fin d,
                  A.updateRow i (Pi.single j 1) (σ r) r : ℤ) : ℝ)|
              ≤ ∑ σ : Equiv.Perm (Fin d), |((Equiv.Perm.sign σ • ∏ r : Fin d,
                  A.updateRow i (Pi.single j 1) (σ r) r : ℤ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _σ : Equiv.Perm (Fin d),
                  ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d := by
                apply Finset.sum_le_sum; intro σ _
                have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                rw [Units.smul_def, zsmul_eq_mul, Int.cast_mul, abs_mul]
                change |((Equiv.Perm.sign σ : ℤ) : ℝ)| * _ ≤ _
                rw [hsign, one_mul, Int.cast_prod, Finset.abs_prod]
                calc ∏ r : Fin d, |(A.updateRow i (Pi.single j 1) (σ r) r : ℝ)|
                    ≤ ∏ _r : Fin d, ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) := by
                      gcongr with r _
                      rw [← Int.cast_abs, Int.abs_eq_natAbs]
                      exact_mod_cast hcr σ r
                  _ = ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d := by
                      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (d.factorial : ℝ) * ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                  nsmul_eq_mul]
        exact_mod_cast hreal
      exact hnat
    intro j
    have hmulv : (A.adjugate.mulVec t j).natAbs ≤
        d * (d.factorial * (d * cauchyBound q ^ (2 * d) + 1) ^ d) * (d * B_y * cauchyBound q ^ d) := by
      have hreal : ((A.adjugate.mulVec t j).natAbs : ℝ) ≤
          (d : ℝ) * ((d.factorial : ℝ) * ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d) *
            ((d : ℝ) * (B_y : ℝ) * (cauchyBound q : ℝ) ^ d) := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Matrix.mulVec, dotProduct, Int.cast_sum]
        calc |∑ i : Fin d, ((A.adjugate j i * t i : ℤ) : ℝ)|
            ≤ ∑ i : Fin d, |((A.adjugate j i * t i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, ((d.factorial : ℝ) * ((d : ℝ) * (cauchyBound q : ℝ) ^ (2 * d) + 1) ^ d) *
                ((d : ℝ) * (B_y : ℝ) * (cauchyBound q : ℝ) ^ d) := by
              apply Finset.sum_le_sum; intro i _
              rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs,
                Int.abs_eq_natAbs, Int.abs_eq_natAbs]
              gcongr
              · exact_mod_cast hadj_entry j i
              · exact_mod_cast ht_entry i
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact_mod_cast hreal
    unfold coeffBoxBound
    rw [hlen]
    calc (ns j).natAbs = k.natAbs * (A.adjugate.mulVec t j).natAbs := Int.natAbs_mul _ _
      _ ≤ (discBound q).factorial * (d * (d.factorial * (d * cauchyBound q ^ (2 * d) + 1) ^ d) *
            (d * B_y * cauchyBound q ^ d)) := Nat.mul_le_mul hk_le hmulv
      _ = (discBound q).factorial * d * d.factorial * (d * cauchyBound q ^ (2 * d) + 1) ^ d *
            (d * B_y * cauchyBound q ^ d) := by simp only [mul_assoc]

/-! ## 4. Computability via `OAI`'s `eff` tactic -/

section Computability

open OAI.NumberTheory.Transcendence.Effective

set_option synthInstance.maxSize 1000

@[local effect] theorem eff_coeffDenom : Eff coeffDenom := by
  eff_list_induction r rs ih
  · unfold coeffDenom; eff
  · rw [coeffDenom, List.foldr_cons]; eff

@[local effect] theorem eff_coeffAbsSum : Eff coeffAbsSum := by
  eff_list_induction r rs ih
  · unfold coeffAbsSum; eff
  · rw [coeffAbsSum, List.foldr_cons]; eff

theorem computable_coeffDenom : Computable coeffDenom := eff_iff_computable.mp eff_coeffDenom
theorem computable_coeffAbsSum : Computable coeffAbsSum := eff_iff_computable.mp eff_coeffAbsSum
theorem computable_cauchyBound : Computable cauchyBound := by
  unfold cauchyBound
  have htrim : Eff coeffTrim := eff_iff_computable.mpr computable_coeffTrim
  have hcd : Eff coeffDenom := eff_coeffDenom
  have hca : Eff coeffAbsSum := eff_coeffAbsSum
  exact eff_iff_computable.mp (by eff)
theorem computable_discBound : Computable discBound := by
  unfold discBound
  have htrim : Eff coeffTrim := eff_iff_computable.mpr computable_coeffTrim
  have hcb : Eff cauchyBound := eff_iff_computable.mpr computable_cauchyBound
  exact eff_iff_computable.mp (by eff)
theorem computable_prescribedC : Computable prescribedC := by
  unfold prescribedC
  have hdb : Eff discBound := eff_iff_computable.mpr computable_discBound
  exact eff_iff_computable.mp (by eff)

theorem computable_coeffBoxBound : Computable₂ coeffBoxBound := by
  unfold coeffBoxBound
  have htrim : Eff coeffTrim := eff_iff_computable.mpr computable_coeffTrim
  have hcb : Eff cauchyBound := eff_iff_computable.mpr computable_cauchyBound
  have hdb : Eff discBound := eff_iff_computable.mpr computable_discBound
  exact eff_iff_computable.mp (by eff)

end Computability

end JSP1049
