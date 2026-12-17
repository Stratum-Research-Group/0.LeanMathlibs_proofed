import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartHomUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_minimalPrimes_of_forall_zero_divisor {A : Type*} [CommRing A] [IsReduced A] [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]
    (hp : ∀ a ∈ p, a ∉ nonZeroDivisors A) : p ∈ minimalPrimes A := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hsub : (p : Set A) ⊆ ⋃ q ∈ (↑hfin.toFinset : Set (Ideal A)), q := by
    intro a ha
    by_contra hn
    apply hp a ha
    refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_nonZeroDivisors_of_mul_eq_zero fun x hx => ?_
    have hmem : x ∈ sInf (⊥ : Ideal A).minimalPrimes := Submodule.mem_sInf.2 fun q hq => by
      have hqp : Ideal.IsPrime q := hq.1.1
      have : x * a ∈ q := by rw [hx]; exact q.zero_mem
      refine (hqp.mem_or_mem this).resolve_right fun haq => hn ?_
      exact Set.mem_biUnion (x := q) (by simpa using hq) haq
    rw [Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨m, hm⟩ := hmem
    simpa using IsReduced.eq_zero x ⟨m, hm⟩
  obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
    (fun q hq _ _ => ((Set.Finite.mem_toFinset hfin).1 hq).1.1)).1 hsub
  have hq' : q ∈ minimalPrimes A := (Set.Finite.mem_toFinset hfin).1 hq
  have hqp : q ≤ p := hq'.2 ⟨inferInstance, bot_le⟩ hpq
  rw [le_antisymm hpq hqp]
  exact hq'

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isoSpec_inv_minimal_not_mem {X : Scheme.{u}} [IsAffine X] [IsNoetherianRing Γ(X, ⊤)] (B : Set X) (hB : IsClosed B)
    (hBn : IsNowhereDense B) (p : PrimeSpectrum Γ(X, ⊤)) (hp : p.asIdeal ∈ minimalPrimes Γ(X, ⊤)) :
    X.isoSpec.inv p ∉ B := by
  intro hx
  have hcomp : PrimeSpectrum.zeroLocus (p.asIdeal : Set Γ(X, ⊤)) ∈
      irreducibleComponents (PrimeSpectrum Γ(X, ⊤)) := by
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes]
    exact ⟨p.asIdeal, hp, rfl⟩
  obtain ⟨o, ho, hne, hos⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hcomp
  have hB' : IsClosed (X.isoSpec.inv ⁻¹' B) := hB.preimage X.isoSpec.inv.continuous
  have hsub : PrimeSpectrum.zeroLocus (p.asIdeal : Set Γ(X, ⊤)) ⊆ X.isoSpec.inv ⁻¹' B := by
    rw [← PrimeSpectrum.closure_singleton]
    exact hB'.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx)
  have hopen : IsOpen (X.isoSpec.inv '' o) := X.isoSpec.inv.isOpenEmbedding.isOpenMap _ ho
  have hin : X.isoSpec.inv '' o ⊆ interior (closure B) :=
    interior_maximal ((Set.image_subset_iff.2 (hos.trans hsub)).trans subset_closure) hopen
  rw [hBn] at hin
  obtain ⟨y, hy⟩ := hne
  exact hin ⟨y, hy, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartHom_unique (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X]
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (φ₁ φ₂ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j)
    (h₁ : φ₁ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)))
    (h₂ : φ₂ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C))) :
    φ₁ = φ₂ := by
  haveI : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  haveI : IsProper ((R.tower W).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  haveI : IsReduced W.variety.X := W.variety.reduced
  haveI : IsNoetherianRing Γ(W.variety.X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.variety.X⟩
  obtain ⟨G, hG, -, hRg⟩ := R.tower_admissible W
  obtain ⟨-, -, -, -, -, -, hGi, -⟩ := hRg j
  haveI := hGi
  haveI : _root_.IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  set q := Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) with hq
  have e : ∀ φ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j, φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = q →
      φ ≫ (R.tower W).p j = q ≫ W.variety.X.isoSpec.inv := by
    intro φ h
    rw [← h, ← Scheme.isoSpec_hom, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine _root_.Desingularization.FunctorialResolution.TowerAppend.hom_ext_of_dense ((R.tower W).p j) G q W.variety.X.isoSpec.inv
    ((q ≫ W.variety.X.isoSpec.inv) ⁻¹ᵁ G) ?_ (fun y hy => hy) (e φ₁ h₁) (e φ₂ h₂)
  rw [dense_iff_inter_open]
  rintro V hV ⟨y, hy⟩
  have hyp : (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum y).asIdeal.IsPrime := (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum y).isPrime
  obtain ⟨P, hP, hPy⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum y).asIdeal) bot_le
  haveI := hP.1.1
  let P' : Spec (CommRingCat.of C) := ⟨P, inferInstance⟩
  have hsp : P' ⤳ y := (PrimeSpectrum.le_iff_specializes P' y).1 hPy
  refine ⟨P', hsp.mem_open hV hy, ?_⟩
  have hpr : (q P').asIdeal = P.comap (algebraMap Γ(W.variety.X, ⊤) C) := rfl
  have hmin : (q P').asIdeal ∈ minimalPrimes Γ(W.variety.X, ⊤) := by
    rw [hpr]
    refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_minimalPrimes_of_forall_zero_divisor _ fun a ha han => ?_
    have h1 : algebraMap Γ(W.variety.X, ⊤) C a ∈ nonZeroDivisors C := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.algebraMap_mem_nonZeroDivisors_subalgebra C han
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) ha h1
  show W.variety.X.isoSpec.inv (q P') ∈ (G : Set W.variety.X)
  rw [hG]
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro n
  exact _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isoSpec_inv_minimal_not_mem (W.boundary n) (W.admissible.1.1 n).1 (W.admissible.1.1 n).2 _ hmin

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartHomUniqueness
