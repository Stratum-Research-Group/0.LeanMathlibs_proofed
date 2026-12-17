import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.HomogeneousUnits
universe u

section

open AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.embedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction y) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x * y) := by
  obtain ⟨n, c, hc, rfl⟩ := hx
  obtain ⟨n', c', hc', rfl⟩ := hy
  exact ⟨n + n', c * c', mul_ne_zero hc hc', by rw [← map_mul, single_mul_single]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_one : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  ⟨0, 1, one_ne_zero, by rw [← AddMonoidAlgebra.one_def, map_one]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_pow {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) (n : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_one
  | succ n ih => rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul ih hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_prod {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (f i)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul (h a) ih

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) : x ≠ 0 := by
  obtain ⟨n, c, hc, rfl⟩ := hx
  intro h0
  rw [← map_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)] at h0
  have := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.embedding_injective h0
  simp [hc] at this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_of_isIntegral_of_eq_integralClosure {L : Type u} [Field L] {B : Type*} [CommRing B] [Algebra B L] (R : Subalgebra B L)
    (S1 : Set L) (hR : (R : Set L) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S1) (x : L) (hx : IsIntegral R x) : x ∈ R := by
  have h1 : IsIntegral (Algebra.adjoin ℤ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S1)) x := by
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic _ x).2 (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic R x).1 hx).elim fun p hp => ⟨p, hp.1, hp.2.1, fun i => ?_⟩)
    have := hp.2.2 i
    rw [hR] at this
    exact Algebra.subset_adjoin this
  show x ∈ (R : Set L)
  rw [hR]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem S1 h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralClosure_subset {L : Type u} [Field L] {B : Type*} [CommRing B] [Algebra B L] (R : Subalgebra B L)
    (hR : ∀ x, IsIntegral R x → x ∈ R) {S : Set L} (hS : S ⊆ R) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S ⊆ (R : Set L) := by
  intro y hy
  have hle : Algebra.adjoin ℤ S ≤ R.restrictScalars ℤ := Algebra.adjoin_le hS
  have hy' : IsIntegral (Algebra.adjoin ℤ S) y := hy
  exact hR y ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic R y).2 (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic _ y).1 hy').elim fun p hp =>
    ⟨p, hp.1, hp.2.1, fun i => hle (hp.2.2 i)⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_integralHull {X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (τ : Fin r → FractionRing A) {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hy : y ∈ (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹))) : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X τ :=
  isIntegral_algebraMap (R := Algebra.adjoin A _) (x := (⟨y, Algebra.subset_adjoin hy⟩ : Algebra.adjoin A _))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralHull_subset (X R : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A)
    (hR : ∀ x, IsIntegral R x → x ∈ R) (hX : X ≤ R) (hta : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) ∈ R)
    (htb : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈ R) : _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X τ ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := by
  intro y hy
  have hle : Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹))) ≤ R :=
    Algebra.adjoin_le (Set.union_subset (Set.union_subset hX (Set.range_subset_iff.2 hta))
      (Set.range_subset_iff.2 htb))
  have hy' : IsIntegral (Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹)))) y := hy
  exact hR y ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic R y).2 (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic _ y).1 hy').elim fun p hp =>
    ⟨p, hp.1, hp.2.1, fun i => hle (hp.2.2 i)⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralHull_eq_self (R : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A)
    (hR : ∀ x, IsIntegral R x → x ∈ R) (hta : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) ∈ R)
    (htb : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈ R) : _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart R τ = (R : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) :=
  Set.Subset.antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralHull_subset R R τ hR le_rfl hta htb) fun _ hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_integralHull τ (Or.inl (Or.inl hy))

end

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pipeLink_localization (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0) (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (g0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hg0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction g0) (hg0m : g0 ∈ C.secondChartAlgebra i l')
    (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g0⁻¹})) τ)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈
      Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g0⁻¹}))
    (w : Fin (C.jetCount i l') → Fin r → ℤ) (c : Fin (C.jetCount i l') → FractionRing A) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) (hxι : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a) = C.jetGenerator i l' a) (a0 : Fin (C.jetCount i l'))
    (h : FractionRing A) (hh : h ≠ 0) (hhW : single 0 h ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) h 0) τ := by
  classical
  have htt : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) = 1 := fun D => by
    rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, add_neg_cancel, mul_inv_cancel₀ (hτ D), ← AddMonoidAlgebra.one_def,
      map_one]
  have hta_inv : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹))⁻¹ :=
    fun D => eq_inv_of_mul_eq_one_left (htt D)
  have hg00 : g0 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom hg0
  have hloc1 : ∀ D, ∃ y ∈ C.secondChartAlgebra i l', ∃ n : ℕ,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) = y * g0⁻¹ ^ n :=
    fun D => (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hg0m hg00).1 (ht D)
  choose y hyX n hyn using hloc1
  have hyD : ∀ D, y D = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) * g0 ^ n D := fun D => by
    rw [hyn D, mul_assoc, ← mul_pow, inv_mul_cancel₀ hg00, one_pow, mul_one]
  have hyhom : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (y D) := fun D => by
    rw [hyD D]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul ⟨_, _, inv_ne_zero (hτ D), rfl⟩ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_pow hg0 _)
  have hy0 : ∀ D, y D ≠ 0 := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom (hyhom D)
  have hyinv : ∀ D, (y D)⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) * g0⁻¹ ^ n D := fun D => by
    rw [hyD D, mul_inv, hta_inv D, inv_pow]
  have hXpset : ((C.thirdChartAlgebra i l' a0 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun m => m * Ring.inverse (C.jetGenerator i l' a0)) '' Set.range (C.jetGenerator i l'))) := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq _ _ _
  have hXpint : ∀ x, IsIntegral (C.thirdChartAlgebra i l' a0) x → x ∈ C.thirdChartAlgebra i l' a0 := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_of_isIntegral_of_eq_integralClosure (C.thirdChartAlgebra i l' a0) _ hXpset x hx
  have hX'Xp : ∀ x ∈ C.secondChartAlgebra i l', x ∈ C.thirdChartAlgebra i l' a0 := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfBlowupAlgebra (C.secondChartAlgebra i l') _ _ hx
  have hJ : ∀ a, C.jetGenerator i l' a = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (w a) (c a)) := fun a => (hxι a).symm
  have hJ0 : ∀ a, C.jetGenerator i l' a ≠ 0 := fun a => by rw [hJ a]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom ⟨w a, c a, hc a, rfl⟩
  have hJrat : ∀ a, C.jetGenerator i l' a * (C.jetGenerator i l' a0)⁻¹ ∈ C.thirdChartAlgebra i l' a0 := fun a => by
    have : C.jetGenerator i l' a * Ring.inverse (C.jetGenerator i l' a0) ∈ ((C.thirdChartAlgebra i l' a0 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := by
      rw [hXpset]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr ⟨C.jetGenerator i l' a, ⟨a, rfl⟩, rfl⟩))
    rwa [Ring.inverse_eq_inv'] at this
  set F : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := g0 * ∏ D, y D with hFdef
  have hFXp : F ∈ C.thirdChartAlgebra i l' a0 :=
    (C.thirdChartAlgebra i l' a0).mul_mem (hX'Xp _ hg0m) (Subalgebra.prod_mem _ fun D _ => hX'Xp _ (hyX D))
  have hFhom : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction F := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul hg0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_prod _ _ hyhom)
  have hF0 : F ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom hFhom
  have hFinv : F⁻¹ = g0⁻¹ * ∏ D, (y D)⁻¹ := by rw [hFdef, mul_inv, Finset.prod_inv_distrib]
  have hg2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (2 • w a0) (c a0 ^ 2)) = C.jetGenerator i l' a0 ^ 2 := by
    rw [hJ a0, ← map_pow]
    congr 1
    rw [pow_two (single (w a0) (c a0)), single_mul_single, two_nsmul, pow_two]
  have hxxim : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c =
      Set.image2 (· * ·) (Set.range (C.jetGenerator i l')) (Set.range (C.jetGenerator i l')) := by
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, by rw [map_mul, hxι, hxι]⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, by rw [map_mul, hxι, hxι]⟩
  set X1 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g0⁻¹}) with hX1def
  set Z0 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X1 τ ∪ (fun m => m * Ring.inverse (C.jetGenerator i l' a0 ^ 2)) ''
      Set.image2 (· * ·) (Set.range (C.jetGenerator i l')) (Set.range (C.jetGenerator i l')) with hZ0
  have hW : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq_chartPart k A r S X1 τ hS (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) (pow_ne_zero 2 (hc a0)), _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.chartPart_integralClosureOfBlowupAlgebra, hxxim, hg2]
  have hX1Z : ∀ x ∈ X1, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_integralHull τ (Or.inl (Or.inl hx))))
  have htaZ : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := fun D =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.mem_integralHull τ (Or.inl (Or.inr ⟨D, rfl⟩))))
  have hg0X1 : g0⁻¹ ∈ X1 := Algebra.subset_adjoin (Or.inr rfl)
  have hFinvZ : F⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := by
    rw [hFinv]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (hX1Z _ hg0X1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet _ _ fun D _ => ?_)
    rw [hyinv D]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (htaZ D) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet (hX1Z _ hg0X1) _)
  have hXpZ : ∀ x ∈ C.thirdChartAlgebra i l' a0, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := by
    intro x hx
    have hx' : x ∈ ((C.thirdChartAlgebra i l' a0 : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := hx
    rw [hXpset] at hx'
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset ?_ ?_)) hx'
    · rintro _ ⟨a, rfl⟩; exact hX1Z _ (X1.algebraMap_mem a)
    · intro z hz; exact hX1Z _ (Algebra.subset_adjoin (Or.inl hz))
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr ⟨C.jetGenerator i l' a * C.jetGenerator i l' a0, ⟨_, ⟨a, rfl⟩, _, ⟨a0, rfl⟩, rfl⟩, ?_⟩)
      simp only [Ring.inverse_eq_inv']
      field_simp [hJ0 a0]
  have hLocInt : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F) x →
      x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hXpint hFXp hF0
  have hLe1 : ∀ x ∈ C.thirdChartAlgebra i l' a0, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hx
  have hFinv1 : F⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _
  have hprod : ∀ D, (y D)⁻¹ = F⁻¹ * (g0 * ∏ D' ∈ Finset.univ.erase D, y D') := fun D => by
    have e : F = y D * (g0 * ∏ D' ∈ Finset.univ.erase D, y D') := by
      rw [hFdef, ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ D)]; ring
    have hQ : g0 * ∏ D' ∈ Finset.univ.erase D, y D' ≠ 0 := fun h0 => hF0 (by rw [e, h0, mul_zero])
    rw [e, mul_inv, mul_assoc, inv_mul_cancel₀ hQ, mul_one]
  have hyinv1 : ∀ D, (y D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := fun D => by
    rw [hprod D]
    exact Subalgebra.mul_mem _ hFinv1 (hLe1 _ ((C.thirdChartAlgebra i l' a0).mul_mem (hX'Xp _ hg0m)
      (Subalgebra.prod_mem _ fun D' _ => hX'Xp _ (hyX D'))))
  have hg0inv1 : g0⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := by
    have e : g0⁻¹ = F⁻¹ * ∏ D, y D := by
      rw [hFdef, mul_inv, mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun D _ => hy0 D), mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ hFinv1 (hLe1 _ (Subalgebra.prod_mem _ fun D _ => hX'Xp _ (hyX D)))
  have htb1 : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := fun D => by
    rw [hyn D]
    exact Subalgebra.mul_mem _ (hLe1 _ (hX'Xp _ (hyX D))) (Subalgebra.pow_mem _ hg0inv1 _)
  have hta1 : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := fun D => by
    have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) = (y D)⁻¹ * g0 ^ n D := by
      rw [hyinv D, mul_assoc, ← mul_pow, inv_mul_cancel₀ hg00, one_pow, mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ (hyinv1 D) (Subalgebra.pow_mem _ (hLe1 _ (hX'Xp _ hg0m)) _)
  have hX1le : X1 ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hLe1 x (hX'Xp x hx)) (Set.singleton_subset_iff.2 hg0inv1))
  have hZ0sub : Z0 ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := by
    refine Set.union_subset (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralHull_subset X1 _ τ hLocInt hX1le hta1 htb1) ?_
    rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
    have e : C.jetGenerator i l' a * C.jetGenerator i l' b * Ring.inverse (C.jetGenerator i l' a0 ^ 2) =
        (C.jetGenerator i l' a * (C.jetGenerator i l' a0)⁻¹) * (C.jetGenerator i l' b * (C.jetGenerator i l' a0)⁻¹) := by
      rw [Ring.inverse_eq_inv']; field_simp [hJ0 a0]
    show C.jetGenerator i l' a * C.jetGenerator i l' b * Ring.inverse (C.jetGenerator i l' a0 ^ 2) ∈ _
    rw [e]
    exact Subalgebra.mul_mem _ (hLe1 _ (hJrat a)) (hLe1 _ (hJrat b))
  have hWsub : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralClosure_subset _ hLocInt hZ0sub
  set f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 h) with hfdef
  have hfhom : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction f := ⟨0, h, hh, rfl⟩
  have hf0 : f ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom hfhom
  have hfZ : f ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Z0 := by rw [← hW]; exact ⟨_, hhW, rfl⟩
  obtain ⟨yy, hyyXp, m, hfm⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hFXp hF0).1 (hWsub hfZ)
  have hyy : yy = f * F ^ m := by
    rw [hfm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hF0, one_pow, mul_one]
  have hyy0 : yy ≠ 0 := by rw [hyy]; exact mul_ne_zero hf0 (pow_ne_zero _ hF0)
  set G : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := F * yy with hGdef
  have hGeq : G = f * F ^ (m + 1) := by rw [hGdef, hyy]; ring
  have hGhom : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction G := by rw [hGeq]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_mul hfhom (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.isHom_pow hFhom _)
  have hG0 : G ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.ne_zero_of_isHom hGhom
  have hGXp : G ∈ C.thirdChartAlgebra i l' a0 := (C.thirdChartAlgebra i l' a0).mul_mem hFXp hyyXp
  have hGinv : G⁻¹ = f⁻¹ * F⁻¹ ^ (m + 1) := by rw [hGeq, mul_inv, inv_pow]
  set R : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := Algebra.adjoin A ((C.thirdChartAlgebra i l' a0 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {G⁻¹}) with hRdef
  have hRint : ∀ x, IsIntegral R x → x ∈ R := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hXpint hGXp hG0
  have hGinvR : G⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr rfl)
  have hXpR : ∀ x ∈ C.thirdChartAlgebra i l' a0, x ∈ R := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hFinvR : F⁻¹ ∈ R := by
    have e : F⁻¹ = G⁻¹ * yy := by rw [hGdef]; field_simp
    rw [e]; exact R.mul_mem hGinvR (hXpR _ hyyXp)
  have hLocR : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (C.thirdChartAlgebra i l' a0) F ≤ R :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (fun x hx => hXpR x hx) hFinvR
  have hfinvR : f⁻¹ ∈ R := by
    have e : f⁻¹ = G⁻¹ * F ^ (m + 1) := by
      rw [hGinv, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hF0), mul_one]
    rw [e]; exact R.mul_mem hGinvR (R.pow_mem (hXpR _ hFXp) _)
  have hWR : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ R := fun x hx =>
    hLocR (hWsub (by rw [← hW]; exact ⟨x, hx, rfl⟩))
  refine ⟨i, l', a0, G, hGhom, hGXp, ?_, fun D => hLocR (htb1 D)⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.integralHull_eq_self R τ hRint (fun D => hLocR (hta1 D)) (fun D => hLocR (htb1 D))]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0}) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx1 =>
      rcases hx1 with hx2 | hx2
      · exact hWR x hx2
      · rw [Set.mem_singleton_iff.1 hx2, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse h 0 hh, Ring.inverse_eq_inv']; exact hfinvR
    | algebraMap a => exact hWR _ (Subalgebra.algebraMap_mem _ a)
    | add x1 x2 _ _ h1 h2 => rw [map_add]; exact R.add_mem h1 h2
    | mul x1 x2 _ _ h1 h2 => rw [map_mul]; exact R.mul_mem h1 h2
  · intro hz
    obtain ⟨y', hy', k', rfl⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hGXp hG0).1 hz
    obtain ⟨a, ha, hay⟩ : y' ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hW]; exact hXpZ _ hy'
    obtain ⟨b, hb, hby⟩ : F⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hW]; exact hFinvZ
    have hmem : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0), x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) h 0 :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) h 0 := Algebra.subset_adjoin (Or.inr rfl)
    refine ⟨a * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 * b ^ (m + 1)) ^ k', Subalgebra.mul_mem _ (hmem a ha)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hinv (Subalgebra.pow_mem _ (hmem b hb) _)) _), ?_⟩
    rw [map_mul, map_pow, map_mul, map_pow, hay, hby, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse h 0 hh, Ring.inverse_eq_inv', hGinv]

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.HomogeneousUnits
