import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegralElementsNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PointFractionField
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.dominates_of_compat {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
    (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K) (f : S' ⟶ S) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f) (x' : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M'.point x') (M.point (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hr
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M').2 ⟨_, hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hr
    have hnu' : ¬ IsUnit s := fun h => hnu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M s).2 h)
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M').2 ⟨_, hC x' s⟩, fun hu => hnu' ?_⟩
    have hu' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M'.point x') (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' x' ((f.stalkMap x').hom s)) := by
      convert hu using 1
      exact hC x' s
    exact (isUnit_map_iff (f.stalkMap x').hom s).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M' _).1 hu')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.compat_cancel {S S' S'' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] [IsIntegral S'']
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K) (M'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S'' k K) (f : S' ⟶ S) (g : S'' ⟶ S')
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f) (hgf : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M'' (g ≫ f)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M' M'' g := by
  intro x'' a
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' x'' ((g.stalkMap x'').hom a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' (g.base x'') a
  set y := f.base (g.base x'')
  have hf' : ∀ c : S.presheaf.stalk y,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' (g.base x'') ((f.stalkMap (g.base x'')).hom c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M y c :=
    fun c => hf (g.base x'') c
  have hgf' : ∀ c : S.presheaf.stalk y,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' x'' ((g.stalkMap x'').hom ((f.stalkMap (g.base x'')).hom c)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M y c := by
    intro c
    have h := hgf x'' c
    rw [Scheme.Hom.stalkMap_comp] at h
    exact h
  obtain ⟨s1, hs1, s2, hs2, hs20, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isFractionField_point M y (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' (g.base x'') a)
  obtain ⟨c1, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hs1
  obtain ⟨c2, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hs2
  have hrel : a * (f.stalkMap (g.base x'')).hom c2 = (f.stalkMap (g.base x'')).hom c1 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_injective M' (g.base x'')
    rw [map_mul, hf', hf', he, div_mul_cancel₀ _ hs20]
  have h2 := congrArg (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' x'' ((g.stalkMap x'').hom z)) hrel
  simp only [map_mul, hgf'] at h2
  rw [he, eq_div_iff hs20, h2]

end

end

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegral_mono {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) :
    IsIntegral B x := by
  have h' := IsIntegral.map_of_comp_eq (R := A) (S := K) (T := B) (U := K)
    (Subalgebra.inclusion h) (RingHom.id K) (by ext; rfl) hx
  simpa using h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalize_le {A R : Subalgebra k K} (hAR : A ≤ R) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField R)
    (hN : IsIntegrallyClosed R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ R := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_of_isIntegral_of_isIntegrallyClosed hF hN x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegral_mono hAR hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.mem_spec_normalize {S' T V : Scheme.{u}} [IsIntegral S'] [IsIntegral V] (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K)
    (M'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel V k K) (N : T ⟶ S') [IsFinite N] (j : V ⟶ T) [IsOpenImmersion j]
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M' M'' (j ≫ N)) (hN : ∀ x, IsIntegrallyClosed (M''.point x)) (v : V) :
    M''.point v ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (M'.point (N.base (j.base v)))) := by
  set w := j.base v with hw
  set b := N.base w with hb
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M''.point v) (M'.point b) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.dominates_of_compat M' M'' (j ≫ N) hC v
  obtain ⟨U', hU', hbU'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_isAffineOpen_mem b
  have hW : IsAffineOpen (N ⁻¹ᵁ U') := hU'.preimage N
  have hwW : w ∈ N ⁻¹ᵁ U' := hbU'
  let Φ : Γ(T, N ⁻¹ᵁ U') →+* K :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' v).comp ((j.stalkMap v).hom.comp (T.presheaf.germ (N ⁻¹ᵁ U') w hwW).hom)
  have hΦ : ∀ c : Γ(S', U'),
      Φ ((N.app U').hom c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' b ((S'.presheaf.germ U' b hbU').hom c) := by
    intro c
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' v ((j.stalkMap v).hom ((N.stalkMap w).hom
        ((S'.presheaf.germ U' b hbU').hom c))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' b ((S'.presheaf.germ U' b hbU').hom c) := by
      have h := hC v ((S'.presheaf.germ U' b hbU').hom c)
      rw [Scheme.Hom.stalkMap_comp] at h
      exact h
    rw [Scheme.Hom.germ_stalkMap_apply] at h1
    exact h1
  have hint : ∀ e : Γ(T, N ⁻¹ᵁ U'), Φ e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (M'.point b) := by
    intro e
    have hfin := N.finite_app U' hU'
    letI : Algebra Γ(S', U') Γ(T, N ⁻¹ᵁ U') := (N.app U').hom.toAlgebra
    have hie : IsIntegral Γ(S', U') e := hfin.to_isIntegral e
    let φ : Γ(S', U') →+* M'.point b :=
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' b).comp (S'.presheaf.germ U' b hbU').hom).codRestrict (M'.point b).toSubring
        (fun c => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M' _)
    have h := IsIntegral.map_of_comp_eq φ Φ (RingHom.ext fun c => (hΦ c).symm) hie
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_normalization.2 h
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isLocalSubalgebra_point M'' v, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalize_le hd.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isFractionField_point M'' v) (hN v), ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M'').1 hx
  obtain ⟨a', rfl⟩ : ∃ a', (j.stalkMap v).hom a' = a :=
    (ConcreteCategory.bijective_of_isIso (j.stalkMap v)).2 a
  let _ : Algebra Γ(T, N ⁻¹ᵁ U') (T.presheaf.stalk w) :=
    (T.presheaf.germ (N ⁻¹ᵁ U') w hwW).hom.toAlgebra
  have hloc := hW.isLocalization_stalk ⟨w, hwW⟩
  obtain ⟨⟨c, d⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hW.primeIdealOf ⟨w, hwW⟩).asIdeal.primeCompl a'
  have hdu : IsUnit ((T.presheaf.germ (N ⁻¹ᵁ U') w hwW).hom d) :=
    IsLocalization.map_units (T.presheaf.stalk w) d
  have hcd := IsLocalization.mk'_spec (T.presheaf.stalk w) c d
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M''.point v) (Φ d) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M'' _).2 (hdu.map (j.stalkMap v).hom)
  refine ⟨Φ c, hint c, Φ d, hint d, hU, ?_⟩
  rw [eq_div_iff hU.2.1]
  have h2 := congrArg (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M'' v ((j.stalkMap v).hom z)) hcd
  simp only [map_mul] at h2
  exact h2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
