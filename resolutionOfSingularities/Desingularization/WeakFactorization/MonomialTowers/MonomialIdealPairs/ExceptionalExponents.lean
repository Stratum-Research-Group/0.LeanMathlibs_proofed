import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.IntersectionCentreBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

omit F in
private lemma iuMono {R S : Subalgebra k K} (h : R ≤ S) {f : K}
    (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R f) :
    _root_.Desingularization.LogRegularModels.IsUnitIn S f := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨h hf.1, hf.2.1, h hf.2.2⟩

omit F in
private lemma iuNe {R : Subalgebra k K} {f : K}
    (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R f) : f ≠ 0 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hf
  exact hf.2.1

omit F in
private lemma iuOne {R : Subalgebra k K} : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

omit F in
private lemma iuMul {R : Subalgebra k K} {f g : K}
    (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R f)
    (hg : _root_.Desingularization.LogRegularModels.IsUnitIn R g) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (f * g) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

omit F in
private lemma iuPow {R : Subalgebra k K} {f : K}
    (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R f) (n : ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact iuOne
  | succ n ih => rw [pow_succ]; exact iuMul ih hf

omit F in
private lemma iuProd {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ c ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f c)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ c ∈ s, f c) :=
  Finset.prod_induction f (fun x => _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (fun _ _ ha hb => iuMul ha hb) iuOne h

theorem exponent_eq_of_log_coordinates {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : SncCoordinates Cd) {G : K} (hG : G ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hJR : J R = _root_.Desingularization.LogRegularModels.spanIn R {G})
    (α : Fin Cd.r → ℕ) (hα : _root_.Desingularization.LogRegularModels.IsUnitIn R (G / ∏ c, ((Cd.e c : Kˣ) : K) ^ α c)) {θ : Subalgebra k K} (hθ : θ ∈ boundaryComponents X π)
    (hRθ : R ≤ θ) (t : Fin Cd.r) (hut : ∀ c, c ≠ t → _root_.Desingularization.LogRegularModels.IsUnitIn θ ((Cd.e c : Kˣ) : K))
    (hgt : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator π θ ((Cd.e t : Kˣ) : K)) : exponent π J θ = α t := by
  rw [exponent_eq_ord_of_generator F hX hJi hR hG hJR hθ hRθ]
  have hne : ∀ c, ((Cd.e c : Kˣ) : K) ≠ 0 := fun c => Units.ne_zero _
  have hQ : _root_.Desingularization.LogRegularModels.IsUnitIn θ
      (∏ c ∈ Finset.univ.erase t, ((Cd.e c : Kˣ) : K) ^ α c) :=
    iuProd _ _ (fun c hc => iuPow (hut c (Finset.ne_of_mem_erase hc)) _)
  have h2 : ∏ c ∈ Finset.univ.erase t, ((Cd.e c : Kˣ) : K) ^ α c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun c _ => pow_ne_zero _ (hne c))
  have key : G / ((Cd.e t : Kˣ) : K) ^ ((α t : ℕ) : ℤ) =
      (G / ∏ c, ((Cd.e c : Kˣ) : K) ^ α c) * ∏ c ∈ Finset.univ.erase t, ((Cd.e c : Kˣ) : K) ^ α c := by
    rw [zpow_natCast, ← Finset.mul_prod_erase Finset.univ (fun c => ((Cd.e c : Kˣ) : K) ^ α c)
      (Finset.mem_univ t), div_mul_eq_mul_div, mul_div_mul_right _ _ h2]
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn θ
      (G / ((Cd.e t : Kˣ) : K) ^ ((α t : ℕ) : ℤ)) := by
    rw [key]; exact iuMul (iuMono hRθ hα) hQ
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow hgt hu

section
variable (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
  {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π) (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η)
include hP hCC hX hξ hη hne

theorem exponent_exceptional_component_eq_add {ζ : Subalgebra k K}
    (hζ : ζ ∈ boundaryComponents (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η)))) (hζX : ζ ∉ X)
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) (hJ : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    exponent (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) (_root_.Desingularization.LogRegularModels.pullback X J) ζ = exponent π J ξ + exponent π J η := by
  obtain ⟨hζX', hζc⟩ := id hζ
  have hX' := normalizedBlowup_snc F hP hX hξ hη hne
  have hPB := pullback_principal_monomial F hX hX'.1
    (fun R' h => exists_dominated_of_mem_normalizedBlowup h) (fun R _ => intersectionCentre_subset ξ η R) hJi hJ
  obtain ⟨R, hR, hd, g, hg, hJR, hJ'ζ, hg', -, -⟩ := hPB.2 ζ hζX'
  rw [exponent_eq_ord_of_generator F hX' hPB.1 hζX' hg' hJ'ζ hζ le_rfl]
  obtain ⟨hRξ, hRη⟩ := le_both_of_dominates_exceptional F hP hX hξ hη hne hζX' hζX' hζX le_rfl hR hd
  obtain ⟨Cd, hCd⟩ := hX.4 R hR
  obtain ⟨i, hiξ, hiu, hig⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hξ hRξ
  obtain ⟨j, hjη, hju, hjg⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hη hRη
  have hij : i ≠ j := by
    rintro rfl
    exact hne (eq_of_closureIdeal_eq F ((F.normal_variety.gen hX.1 hR).2 ⟨hξ.1, hRξ⟩)
      ((F.normal_variety.gen hX.1 hR).2 ⟨hη.1, hRη⟩) (hiξ.trans hjη.symm))
  have hg3 := hg
  obtain ⟨hgR, hg0, hgrad⟩ := hg3
  obtain ⟨α, hα⟩ := F.snc_log_coordinates.mono Cd
    (isEssentiallyFiniteType_of_mem F.normal_variety hX.1 hR) hCd g hgR hg0 hgrad
  rw [exponent_eq_of_log_coordinates F hX hJi hR Cd hCd hg hJR α hα hξ hRξ i hiu hig,
    exponent_eq_of_log_coordinates F hX hJi hR Cd hCd hg hJR α hα hη hRη j hju hjg]
  have hCR := intersectionCentre_eq_span_coords F hP hX hξ hη hne hR Cd hiξ hjη
  obtain ⟨Cd', g0, i₀, z, fe, fy, ue, uy, hCd', -, hz, hg0e, hue, -, he, -, -, -, -, hfe0, -, hinj, -, -⟩ :=
    hCC K X π (intersectionCentre ξ η) R ζ Cd {i, j} ∅ hX (permissible_intersectionCentre F hX hξ hη hne)
      hR hCd (Or.inl ⟨i, by simp⟩) hCR hζX' hd
  obtain ⟨l, -, hlu, hlg⟩ := exists_log_coordinate_of_component F hX' hζX' Cd' hCd' hζ le_rfl
  have hnu : ∀ c, c = i ∨ c = j →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ ((Cd.e c : Kˣ) : K) := by
    intro c hc hu
    have hcR : ((Cd.e c : Kˣ) : K) ∈ R := (log_coordinate_mem_monomials F hX hR Cd hCd c).1
    have hnR : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R ((Cd.e c : Kˣ) : K) := by
      intro hR'
      rcases hc with rfl | rfl
      · exact hig.2.1 (iuMono hRξ hR')
      · exact hjg.2.1 (iuMono hRη hR')
    have hn : ((Cd.e c : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ζ :=
      hd.2 (show ((Cd.e c : Kˣ) : K) ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R _ from ⟨hcR, hnR⟩)
    exact hn.2 hu
  have hi0 : i₀ = l := by
    by_contra h0
    have hgu : _root_.Desingularization.LogRegularModels.IsUnitIn ζ g0 := by
      rw [hg0e]; exact iuMul hz (hlu i₀ h0)
    have key : ∀ c, c = i ∨ c = j → fe c = some l := by
      intro c hc
      have hcS : c ∈ ({i, j} : Finset (Fin Cd.r)) := by rcases hc with rfl | rfl <;> simp
      have hec := he c
      rw [if_pos hcS] at hec
      cases h : fe c with
      | none =>
        rw [h] at hec
        exfalso
        apply hnu c hc
        rw [hec]
        exact iuMul (iuMul hgu (hue c)) iuOne
      | some i' =>
        rw [h] at hec
        by_cases hil : i' = l
        · rw [hil]
        · exfalso
          apply hnu c hc
          rw [hec]
          exact iuMul (iuMul hgu (hue c)) (hlu i' hil)
    have h1 := key i (Or.inl rfl)
    have h2 := key j (Or.inr rfl)
    exact hij (hinj i j (h1.trans h2.symm) (by rw [h1]; exact Option.some_ne_none l))
  subst hi0
  have hne0 : ((Cd'.e i₀ : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hMu : ∀ c, ∃ M : K, _root_.Desingularization.LogRegularModels.IsUnitIn ζ M ∧
      ((Cd.e c : Kˣ) : K) = (if c ∈ ({i, j} : Finset (Fin Cd.r)) then g0 else 1) * ue c * M := by
    intro c
    refine ⟨_, ?_, he c⟩
    cases h : fe c with
    | none => exact iuOne
    | some i' => exact hlu i' (fun h' => hfe0 c (h.trans (congrArg some h')))
  have hcu : ∀ c, _root_.Desingularization.LogRegularModels.IsUnitIn ζ
      (((Cd.e c : Kˣ) : K) / ((Cd'.e i₀ : Kˣ) : K) ^ (if c ∈ ({i, j} : Finset (Fin Cd.r)) then 1 else 0)) := by
    intro c
    obtain ⟨M, hM, hec⟩ := hMu c
    by_cases hcS : c ∈ ({i, j} : Finset (Fin Cd.r))
    · rw [if_pos hcS] at hec
      rw [if_pos hcS, hec, hg0e, pow_one,
        show z * ((Cd'.e i₀ : Kˣ) : K) * ue c * M / ((Cd'.e i₀ : Kˣ) : K) = z * ue c * M by
          rw [div_eq_iff hne0]; ring]
      exact iuMul (iuMul hz (hue c)) hM
    · rw [if_neg hcS] at hec
      rw [if_neg hcS, pow_zero, div_one, hec, one_mul]
      exact iuMul (hue c) hM
  have hsum : ∑ c, (if c ∈ ({i, j} : Finset (Fin Cd.r)) then 1 else 0) * α c = α i + α j := by
    have h : ∀ c, (if c ∈ ({i, j} : Finset (Fin Cd.r)) then 1 else 0) * α c =
        if c ∈ ({i, j} : Finset (Fin Cd.r)) then α c else 0 := fun c => by split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]
  have hU := iuProd Finset.univ _ (fun c _ => iuPow (hcu c) (α c))
  have hP : ∏ c, ((Cd.e c : Kˣ) : K) ^ α c =
      (∏ c, (((Cd.e c : Kˣ) : K) / ((Cd'.e i₀ : Kˣ) : K) ^
        (if c ∈ ({i, j} : Finset (Fin Cd.r)) then 1 else 0)) ^ α c) * ((Cd'.e i₀ : Kˣ) : K) ^ (α i + α j) := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [pow_mul, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hne0)]
  have hfin : _root_.Desingularization.LogRegularModels.IsUnitIn ζ
      (g / ((Cd'.e i₀ : Kˣ) : K) ^ (((α i + α j : ℕ) : ℤ))) := by
    rw [zpow_natCast]
    have hUne := iuNe hU
    have eq : g / ((Cd'.e i₀ : Kˣ) : K) ^ (α i + α j) = (g / ∏ c, ((Cd.e c : Kˣ) : K) ^ α c) *
        ∏ c, (((Cd.e c : Kˣ) : K) / ((Cd'.e i₀ : Kˣ) : K) ^
          (if c ∈ ({i, j} : Finset (Fin Cd.r)) then 1 else 0)) ^ α c := by
      rw [hP, eq_comm, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero hUne (pow_ne_zero _ hne0)) (pow_ne_zero _ hne0)]
      ring
    rw [eq]
    exact iuMul (iuMono hd.1 hα) hU
  rw [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow hlg hfin]
  push_cast
  ring

end
end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
