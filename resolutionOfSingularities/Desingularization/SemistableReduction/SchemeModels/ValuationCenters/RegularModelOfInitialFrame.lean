import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.ExistenceOfCenters
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.SemistableReduction.SchemeModels.ValuationCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem aux_nonUnits_mul_mem {R : Subalgebra k K} {r x : K} (hr : r ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : r * x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.mul_mem hr hx.1, ?_⟩
  rintro ⟨-, h0, hi⟩
  have hr0 : r ≠ 0 := left_ne_zero_of_mul h0
  have hx0 : x ≠ 0 := right_ne_zero_of_mul h0
  apply hx.2
  refine ⟨hx.1, hx0, ?_⟩
  have e : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  rw [e]
  exact R.mul_mem hr hi

private theorem aux_nonUnits_add_mem {R : Subalgebra k K}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x y : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hy : y ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : x + y ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.add_mem hx.1 hy.1, ?_⟩
  rintro ⟨-, hs0, hsi⟩
  have key : ∀ z : K, z ∈ _root_.Desingularization.LogRegularModels.nonUnits R → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (z * (x + y)⁻¹) := by
    rintro z hz ⟨-, h0, hi⟩
    apply hz.2
    have hz0 : z ≠ 0 := left_ne_zero_of_mul h0
    refine ⟨hz.1, hz0, ?_⟩
    have e : z⁻¹ = (z * (x + y)⁻¹)⁻¹ * (x + y)⁻¹ := by
      rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e]
    exact R.mul_mem hi hsi
  have ha : x * (x + y)⁻¹ ∈ R := R.mul_mem hx.1 hsi
  have hc : (x + y) * (x + y)⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hb : 1 - x * (x + y)⁻¹ = y * (x + y)⁻¹ := by linear_combination -hc
  rcases hR _ ha with h | h
  · exact key x hx h
  · rw [hb] at h
    exact key y hy h

theorem one_mem_of_one_mem_pullback {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R R₀ : Subalgebra k K}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR₀ : R₀ ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates R R₀) (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X J R) : (1 : K) ∈ J R₀ := by
  rw [_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX hR hR₀ hd] at h
  by_contra h1
  have hsub : J R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro f hf
    have hfR₀ : f ∈ R₀ := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.idl_subset hX hJ hR₀ hf
    refine hd.2 ⟨hfR₀, ?_⟩
    rintro ⟨-, hf0, hfi⟩
    apply h1
    have h2 := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.one_mem_spanIn_of_inv_mem (R := R₀) (T := J R₀) (Submodule.subset_span hf) hf0 hfi
    rwa [_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.spanIn_idl_eq hX hJ hR₀] at h2
  let P : Submodule R K :=
    { carrier := _root_.Desingularization.LogRegularModels.nonUnits R
      add_mem' := fun ha hb => aux_nonUnits_add_mem hR ha hb
      zero_mem' := ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩
      smul_mem' := fun c _ hx => by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact aux_nonUnits_mul_mem c.2 hx }
  have hle : Submodule.span R (J R₀) ≤ P := Submodule.span_le.mpr hsub
  have h1R : (1 : K) ∈ P := hle h
  exact h1R.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem one_mem_spanIn_of_one_mem_radical {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R I) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R I := by
  obtain ⟨-, n, hn⟩ := h
  rwa [one_pow] at hn

theorem regularModelOfInitialFrame (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hNV : Desingularization.SemistableReduction.BallPresentations.NormalizedBlowupIsVariety k) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k)
    (hSR : Desingularization.SemistableReduction.SchemeModels.RegularOfStrictNormalCrossings k) : Desingularization.SemistableReduction.SchemeModels.RegularModelOfInitialFrame k := by
  intro K _ _ F _hPU hE
  have hπR : ∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.pullback F.X F.π R = F.π R := fun R hR =>
    _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem F.var F.idl hR
  have hadmπ : F.IsAdmissibleIdeal F.X F.π := by
    refine ⟨F.idl, F.πinv, fun R hR f hf => ?_⟩
    rw [hπR R hR] at hf
    exact ⟨_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.idl_subset F.var F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hstab : (Desingularization.SemistableReduction.SchemeModels.trivialChain F).IsStable F.X F.π :=
    ⟨hadmπ, fun m hm => by simp [Desingularization.SemistableReduction.SchemeModels.trivialChain] at hm⟩
  obtain ⟨I, ⟨hIadm, -⟩, hIT, -⟩ := hE F.π F.π F.π F.π (1 / 4) (1 / 2) hstab hstab hstab hstab
    (by norm_num) (by norm_num) (fun w hw h => by
      exfalso
      rw [hw.2] at h
      have := Real.exp_pos (-1)
      linarith)
  obtain ⟨hIcoh, hIinv, hIcos⟩ := hIadm
  have hIone : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h1
    have h2 := hIcos R hR (by rw [hπR R hR]; exact h1)
    have h3 := one_mem_spanIn_of_one_mem_radical h2
    rwa [_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.spanIn_idl_eq F.var hIcoh hR] at h3
  obtain ⟨hWvar, hWinv, -, hWmem, -⟩ := hNV K 0 F F.X I F.var F.inv hIcoh hIinv
  have hWdom : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, ∃ R₀ ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R R₀ := by
    rintro R ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩
    exact ⟨R₀, hR₀, hd⟩
  have hlog : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R := by
    intro R hR
    by_cases h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback F.X F.π R
    · obtain ⟨R₀, hR₀, hd⟩ := hWdom R hR
      have hRloc := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isLocalSubalgebra_of_mem hWvar hR
      have hπ1 : (1 : K) ∈ F.π R₀ := one_mem_of_one_mem_pullback F.var F.idl hRloc hR₀ hd h1
      have hR₀W := hWmem R₀ hR₀ (hIone R₀ hR₀ hπ1)
      have hRR₀ : R = R₀ := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.eq_of_dominates_of_mem hWvar hRloc hR hR₀W
        (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl R) hd
      subst hRR₀
      show Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback F.X F.π R))
      rw [hπR R hR₀]
      exact F.reg R hR₀ hπ1
    · obtain ⟨w, hw, hwR, hwc⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_mem_link_hasCenter_of_one_not_mem_pullback F hWvar hWdom hR h1
      obtain ⟨R', hR', hwc', c, τ, -⟩ := hIT w hw
      have e : R' = R := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.center_unique hWvar hwR hR' hR hwc' hwc
      subst e
      exact ⟨c⟩
  obtain ⟨V', ⟨m, hmcoh, hmmono, rfl⟩, hRNC, -⟩ := hTR K 0 F (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I)
    (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) ⟨I, ⟨hIcoh, hIinv, hIcos⟩, rfl⟩
    ⟨fun _ h => h, fun R hR => _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_chart_of_mem hWvar hR⟩ hlog
  have hV'var := (hNV K 0 F (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m hWvar hWinv hmcoh
    (_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isInvariantIdeal_of_grading_zero F.G hmcoh)).1
  refine ⟨I, m, hIcoh, hmcoh, hWvar, hV'var, hIone, ?_, ?_⟩
  · intro R hR h1
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hmR⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_finite_generators_of_mem hWvar hmcoh hR
    have hmono := hmmono R hR
    have hfm : f ∈ m R := by rw [hmR]; exact Submodule.subset_span hfS
    obtain ⟨g, hgm, hgmono⟩ : ∃ g, g ∈ m R ∧ g ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R := by
      by_contra hne
      have hempty : m R ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun g hg => hne ⟨g, hg.1, hg.2⟩)
      rw [hmono, hempty] at hfm
      apply hf0
      have hf' : f ∈ Submodule.span R (∅ : Set K) := hfm
      rwa [Submodule.span_empty, Submodule.mem_bot] at hf'
    have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} := one_mem_spanIn_of_one_mem_radical (hgmono.2.2 h1)
    have h3 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (m R) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hgm) h2
    rwa [_root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.spanIn_idl_eq hWvar hmcoh hR] at h3
  · intro R hR
    exact hSR K _ (_root_.Desingularization.LogRegularModels.pullback F.X F.π) hV'var R hR (hRNC R hR)
end Desingularization.SemistableReduction.SchemeModels.ValuationCenters

namespace Desingularization.SemistableReduction.SchemeModels
universe u
theorem regularModelOfInitialFrame (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hNV : Desingularization.SemistableReduction.BallPresentations.NormalizedBlowupIsVariety k) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k)
    (_hC : Desingularization.SemistableReduction.SchemeModels.ExistsValuationCenter k) (hSR : Desingularization.SemistableReduction.SchemeModels.RegularOfStrictNormalCrossings k) : Desingularization.SemistableReduction.SchemeModels.RegularModelOfInitialFrame k := by
  exact _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.regularModelOfInitialFrame k hNV hTR hSR
end Desingularization.SemistableReduction.SchemeModels
