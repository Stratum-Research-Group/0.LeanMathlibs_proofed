import Desingularization.SemistableReduction.PolydiscInvariance.PartialInverse
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.PullbackChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {L : IntermediateField k Ω}

theorem apply_algebraMap_eq_one_of_le_one (hk : ∀ c : k, w (algebraMap k Ω c) ≤ 1) : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := by
  intro c hc
  have h1 : w (algebraMap k Ω c) * w (algebraMap k Ω c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : w (algebraMap k Ω c) < 1 := lt_of_le_of_ne (hk c) hne
  have h2 : w (algebraMap k Ω c) * w (algebraMap k Ω c⁻¹) < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hlt (hk _)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem aeval_le_one {ι : Type} (hk : ∀ c : k, w (algebraMap k Ω c) ≤ 1) (t : ι → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (p : MvPolynomial ι k) : w (aeval t p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add p q hp hq => rw [map_add]; exact le_trans (w.map_add _ _) (max_le hp hq)
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (ht n)

theorem restrict_apply (z : L) : Desingularization.restrict w L z = w (z : Ω) := rfl

theorem exists_pow_eq_prod_zpow_of_eq_rationalRank {r : ℕ} (hA : BddAbove {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x})
    (hr : r = Desingularization.rationalRank (Desingularization.restrict w L)) (x : Fin r → Ω) (hxL : ∀ i, x i ∈ L) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (z : Ω) (hzL : z ∈ L) (hz : z ≠ 0) :
    ∃ (n : ℕ) (a : Fin r → ℤ), 0 < n ∧ w z ^ n = ∏ i, w (x i) ^ a i := by
  by_contra hne
  push Not at hne
  let y : Fin (r + 1) → L := Fin.snoc (fun i => (⟨x i, hxL i⟩ : L)) ⟨z, hzL⟩
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have hy : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) y := by
    refine ⟨fun i => ?_, fun a ha => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [y, Fin.snoc_last]; intro h; exact hz (congrArg Subtype.val h)
      · simp only [y, Fin.snoc_castSucc]; intro h; exact hx.1 j (congrArg Subtype.val h)
    · rw [Fin.prod_univ_castSucc] at ha
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, restrict_apply] at ha
      set Q := ∏ i : Fin r, w (x i) ^ a (Fin.castSucc i) with hQ
      rcases lt_trichotomy (a (Fin.last r)) 0 with hm | hm | hm
      · exfalso
        have e1 : w z ^ (-(a (Fin.last r))) = Q := by
          rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_left ha).symm
        have e2 : w z ^ (-(a (Fin.last r))).toNat = ∏ i, w (x i) ^ a (Fin.castSucc i) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ (by omega) e2
      · have hQ1 : Q = 1 := by rw [hm, zpow_zero, mul_one] at ha; exact ha
        have h0 := hx.2 _ hQ1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hm
        · exact congrFun h0 j
      · exfalso
        have e1 : w z ^ (a (Fin.last r)) = ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [← hQ]; exact eq_inv_of_mul_eq_one_right ha
        have e2 : w z ^ (a (Fin.last r)).toNat = ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ (by omega) e2
  have : r + 1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) := le_csSup hA ⟨y, hy⟩
  omega

theorem exists_aeval_lt_one_of_eq_residueTrdeg {s : ℕ} (hA : BddAbove {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w L) W})
    (hs : s = Desingularization.residueTrdeg k (Desingularization.restrict w L)) (W : Fin s → Ω) (hWL : ∀ i, W i ∈ L) (z : Ω) (hzL : z ∈ L)
    (hle : ∀ p : MvPolynomial (Fin (s + 1)) k, w (aeval (Fin.cons z W : Fin (s + 1) → Ω) p) ≤ 1) :
    ∃ p : MvPolynomial (Fin (s + 1)) k, p ≠ 0 ∧ w (aeval (Fin.cons z W : Fin (s + 1) → Ω) p) < 1 := by
  by_contra hne
  push Not at hne
  let Y : Fin (s + 1) → L := Fin.cons (⟨z, hzL⟩ : L) (fun i => (⟨W i, hWL i⟩ : L))
  have hY : (fun i => ((Y i : L) : Ω)) = (Fin.cons z W : Fin (s + 1) → Ω) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Y]
  have hResiduesAlgIndep : Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w L) Y := by
    intro p hp
    rw [restrict_apply]
    have e : ((aeval Y p : L) : Ω) = aeval (fun i => ((Y i : L) : Ω)) p := by
      have h := MvPolynomial.comp_aeval_apply (f := Y) (L.val) p
      simpa using h.symm
    rw [e, hY]
    exact le_antisymm (hle p) (hne p hp)
  have : s + 1 ≤ Desingularization.residueTrdeg k (Desingularization.restrict w L) := le_csSup hA ⟨Y, hResiduesAlgIndep⟩
  omega
end
end Desingularization.SemistableReduction.CubeTranslations.PullbackChart
