import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealProducts
open DirectSum
open scoped Pointwise

universe u

section

section
variable {k A K'' : Type u} [CommRing k] [CommRing A] [Algebra k A] [Field K''] [Algebra k K'']
  (ι : A →ₐ[k] K'') {R : Subalgebra k K''}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_image_ideal_span (hER : ι.range ≤ R) (S : Set A) :
    Submodule.span R (ι '' ↑(Ideal.span S)) = Submodule.span R (ι '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Ideal.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    have h := Submodule.smul_mem _ (⟨ι a, hER (AlgHom.mem_range_self ι a)⟩ : R) hx
    rwa [Subalgebra.smul_def] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_image_mul (I' J' : Ideal A) :
    Submodule.span R (ι '' ↑(I' * J')) = Submodule.span R (ι '' I') * Submodule.span R (ι '' J') := by
  rw [Submodule.span_mul_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mul_induction_on (C := fun x => ι x ∈ Submodule.span R (ι '' ↑I' * ι '' ↑J')) hx ?_ ?_
    · intro i hi j hj
      rw [map_mul]
      exact Submodule.subset_span (Set.mul_mem_mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i * j, Ideal.mul_mem_mul hi hj, map_mul ι i j⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mul_ideal_eq_span_image_mul {I J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K''} {I' J' : Ideal A} (hI : I R = (Submodule.span R (ι '' I') : Set K''))
    (hJ : J R = (Submodule.span R (ι '' J') : Set K'')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealMul I J R = (Submodule.span R (ι '' ↑(I' * J')) : Set K'') := by
  show ((Submodule.span R _ : Submodule R K'') : Set K'') = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_image_mul, hI, hJ]
  congr 1
  have e : {f | ∃ a ∈ (Submodule.span R (ι '' I') : Set K''), ∃ b ∈ (Submodule.span R (ι '' J') : Set K''),
      f = a * b} = (Submodule.span R (ι '' I') : Set K'') * (Submodule.span R (ι '' J') : Set K'') := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [e, ← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_one_eq_span_image_top (hER : ι.range ≤ R) :
    Submodule.span R ({1} : Set K'') = Submodule.span R (ι '' ↑(⊤ : Ideal A)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ rfl
    exact Submodule.subset_span ⟨1, trivial, map_one ι⟩
  · rintro _ ⟨a, _, rfl⟩
    have h := Submodule.smul_mem (Submodule.span R ({1} : Set K'')) (⟨ι a, hER (AlgHom.mem_range_self ι a)⟩ : R)
      (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at h

variable {K' : Type u} [Field K'] [Algebra K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_ideal_fold_eq (𝒜 : ℤ → AddSubgroup A) (T : K'')
    (hw : ∀ l : ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l R =
      (Submodule.span R (ι '' ↑(Ideal.span (𝒜 l : Set A))) : Set K''))
    (J0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'') (J0' : Ideal A) (h0 : J0 R = (Submodule.span R (ι '' ↑J0') : Set K'')) (L : List ℤ) :
    (L.foldr (fun (l : ℤ) J => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l) J) J0) R =
      (Submodule.span R (ι '' ↑((L.map fun l : ℤ => Ideal.span (𝒜 l : Set A)).prod * J0')) : Set K'') := by
  induction L with
  | nil => simpa using h0
  | cons l L ih =>
    rw [List.foldr_cons, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mul_ideal_eq_span_image_mul ι (hw l) ih, List.map_cons, List.prod_cons, mul_assoc]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.list_prod_map_range {M : Type*} [CommMonoid M] (F : ℕ → M) (n : ℕ) :
    ((List.range n).map F).prod = ∏ l ∈ Finset.range n, F l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.flatMap_singleton_natCast (L : List ℕ) :
    List.flatMap (fun (a : ℕ) => ([(a : ℤ)] : List ℤ)) L = List.map (fun (a : ℕ) => (a : ℤ)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_ideal_eq_span_prod (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealIsSpanProd.{u} p := by
  intro A _ _ 𝒜 r0 T' w K' K'' _ _ _ _ _ _ ι c f hA hD R hR
  obtain ⟨hdom, hinj0, _, _, hI, hM, hr0, _, _, hw, hwd, _, _⟩ := hA
  obtain ⟨hinj, _, htr, _, _, _, _, _, hwt⟩ := hD
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI hM
  have hZ : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'' = ι.toRingHom.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A) :=
    RingHom.ext (fun x => (ι.commutes x).symm)
  have : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'' :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (by rw [hZ]; exact hinj.comp hinj0)
  obtain ⟨P', hP', rfl⟩ := hR
  have hER : ι.range ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _
  have hwl : ∀ l : ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') (ι T') l (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') =
      (Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (ι '' ↑(Ideal.span (𝒜 l : Set A))) : Set K'') := by
    intro l
    show ((Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') _ : Submodule (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') K'') : Set K'') = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_image_ideal_span ι hER, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_ideal_eq 𝒜 ι hr0 hw hwd htr hwt hP' l]
  have h0 : (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(1 : K'')}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') =
      (Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (ι '' ↑(⊤ : Ideal A)) : Set K'') := by
    show ((Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') _ : Submodule (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') K'') : Set K'') = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_one_eq_span_image_top ι hER]
  have hf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.weighted_ideal_fold_eq ι 𝒜 (ι T') hwl (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(1 : K'')}) ⊤ h0
    ((List.range r0).map (fun a : ℕ => (a : ℤ)))
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct
  have hL : (do let a ← List.range r0; pure (a : ℤ)) = (List.range r0).map (fun a : ℕ => (a : ℤ)) := by
    simp only [List.bind_eq_flatMap, List.pure_def]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.flatMap_singleton_natCast _
  rw [hL, hf, Ideal.mul_top, List.map_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.list_prod_map_range]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealProducts
