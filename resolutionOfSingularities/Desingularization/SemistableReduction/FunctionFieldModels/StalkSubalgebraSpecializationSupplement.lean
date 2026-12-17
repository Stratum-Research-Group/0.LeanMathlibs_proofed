import Desingularization.SemistableReduction.SchemeModels.AffineCharts.LocalGeneratorsOnNormalVarieties
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace StalkSpecialization
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToField_stalkSpecializes {x' x : S} (h : x' ⤳ x) (a : S.presheaf.stalk x) :
    AffineCharts.stalkToField M x' ((S.presheaf.stalkSpecializes h).hom a) = AffineCharts.stalkToField M x a := by
  simp only [AffineCharts.stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf _ h a)

theorem stalkSubalgebra_le_of_specializes {x' x : S} (h : x' ⤳ x) : M.stalkSubalgebra x ≤ M.stalkSubalgebra x' := by
  intro y hy
  rw [AffineCharts.stalkSubalgebra_eq_stalkImage] at hy ⊢
  obtain ⟨a, rfl⟩ := hy
  exact ⟨_, stalkToField_stalkSpecializes M h a⟩

theorem isUnit_iff_isUnit_stalkToField (x : S) (a : S.presheaf.stalk x) : IsUnit a ↔ _root_.Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (AffineCharts.stalkToField M x a) := by
  rw [← _root_.Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.coe_stalkEquivStalkSubalgebra, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff]
  exact (isUnit_map_iff (AffineCharts.stalkEquivStalkSubalgebra M x) a).symm

theorem isLocalRing_stalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (AffineCharts.stalkEquivStalkSubalgebra M x).toRingHom (AffineCharts.stalkEquivStalkSubalgebra M x).surjective

theorem isLocalSubalgebra_stalkSubalgebra (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (M.stalkSubalgebra x) :=
  Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.2 (isLocalRing_stalkSubalgebra M x)

theorem one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates (hPL : StalkSubalgebraMemSpecSelf k) (hDU : DominationDeterminesPoint k) (I : S.IdealSheafData) {x x' : S} (hx : x' ⤳ x)
    {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : FunctionFieldModel S₂ k K) {w w' : S₂} (hw : w' ⤳ w)
    (hd : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra w) (M.stalkSubalgebra x)) (hd' : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra w') (M.stalkSubalgebra x')) {g : K} (hg : g ∈ M₂.stalkSubalgebra w)
    (hrad : _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M₂.stalkSubalgebra w)) = _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) {g}) :
    (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x') ↔ _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') g := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V' : S.affineOpens := ⟨V, hV⟩
  have hxV' : x ∈ (V' : S.Opens) := hxV
  have hx'V : x' ∈ (V' : S.Opens) := hx.mem_open V.isOpen hxV
  let T := AffineCharts.sectionsToField M (V' : S.Opens) (AffineCharts.genericPoint_mem hxV') '' (I.ideal V' : Set Γ(S, (V' : S.Opens)))
  have hTx : M.idealOfIdealSheaf I (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T := AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image M I V' x hxV'
  have hTx' : M.idealOfIdealSheaf I (M.stalkSubalgebra x') = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x') T := AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image M I V' x' hx'V
  have hTs : ∀ y : S, (hy : y ∈ (V' : S.Opens)) → T ⊆ M.stalkSubalgebra y := by
    rintro y hy _ ⟨a, -, rfl⟩
    have e := AffineCharts.stalkToField_germ M (V' : S.Opens) y hy a
    rw [← e, AffineCharts.stalkSubalgebra_eq_stalkImage]
    exact ⟨_, rfl⟩
  have hRR : M₂.stalkSubalgebra w ≤ M₂.stalkSubalgebra w' := stalkSubalgebra_le_of_specializes M₂ hw
  have hPR : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M₂.stalkSubalgebra w) = _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w) T := by
    rw [Domination.pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ w) hd, hTx, Domination.spanIn_spanIn hd.1]
  constructor
  · intro h1
    rw [hTx'] at h1
    have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w') T := Domination.spanIn_mono hd'.1 T h1
    by_contra hU
    have hTN : T ⊆ _root_.Desingularization.LogRegularModels.nonUnits (M₂.stalkSubalgebra w') := by
      intro t ht
      have htR : t ∈ M₂.stalkSubalgebra w := hd.1 (hTs x hxV' ht)
      have htrad : t ∈ _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) {g} := by
        rw [← hrad]
        exact ⟨htR, 1, by rw [pow_one, hPR]; exact AffineCharts.mem_spanIn_of_mem (AffineCharts.mem_spanIn_of_mem ht)⟩
      obtain ⟨-, n, hn⟩ := htrad
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
      refine ⟨hRR htR, fun htu => hU ?_⟩
      have hu1 := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff (⟨t, hRR htR⟩ : M₂.stalkSubalgebra w')).1 htu
      have hu2 := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff ((⟨t, hRR htR⟩ : M₂.stalkSubalgebra w') ^ n)).2 (hu1.pow n)
      have hpow : _root_.Desingularization.LogRegularModels.IsUnitIn (M₂.stalkSubalgebra w') (t ^ n) := by simpa using hu2
      rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_comm] at hpow
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hpow (hRR hg) (hRR r.2)
    have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w') (_root_.Desingularization.LogRegularModels.nonUnits (M₂.stalkSubalgebra w')) := Submodule.span_mono hTN h1'
    rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq (isLocalSubalgebra_stalkSubalgebra M₂ w')] at h2
    exact h2.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _)
  · intro hu
    have hgrad : g ∈ _root_.Desingularization.LogRegularModels.radical (M₂.stalkSubalgebra w) (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M₂.stalkSubalgebra w)) := by
      rw [hrad]; exact ⟨hg, 1, by rw [pow_one]; exact AffineCharts.mem_spanIn_of_mem rfl⟩
    obtain ⟨-, n, hn⟩ := hgrad
    rw [hPR, Domination.spanIn_spanIn le_rfl] at hn
    have hn' : g ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w') T := Domination.spanIn_mono hRR T hn
    have h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₂.stalkSubalgebra w') T := by
      have hinv : (g ^ n)⁻¹ ∈ M₂.stalkSubalgebra w' := by rw [← inv_pow]; exact pow_mem hu.2.2 n
      have := AffineCharts.mul_mem_spanIn hinv hn'
      rwa [inv_mul_cancel₀ (pow_ne_zero n hu.2.1)] at this
    rw [hTx']
    exact Domination.one_mem_spanIn_of_dominates hd' (hPL K S₂ M₂ w') (hTs x' hx'V)
      (Submodule.span_mono (fun t ht => AffineCharts.mem_spanIn_of_mem ht) h1)
end StalkSpecialization
end Desingularization.SemistableReduction.SchemeModels

