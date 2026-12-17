import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.GradedAlgebra.Radical
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
universe u

section

open DirectSum

section
variable {A B : Type u} [CommRing A] [CommRing B]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage (ρ : A →+* B) (P : Ideal A) : Prop := ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap ρ = P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HasLocalSections (ρ : A →+* B) : Prop :=
  ∀ P0 : Ideal A, P0.IsPrime → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ P0 → ∃ a : A, a ∉ P0 ∧ ∃ σ : B →+* Localization.Away a,
    σ.comp ρ = algebraMap A (Localization.Away a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.memSpecImage_of_section {ρ : A →+* B} {a : A} (σ : B →+* Localization.Away a) (hσ : σ.comp ρ = algebraMap A _)
    (P : Ideal A) [hP : P.IsPrime] (ha : a ∉ P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ P := by
  let L := Localization.Away a
  have hd : Disjoint (Submonoid.powers a : Set A) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact ha (hP.mem_of_pow_mem n hn)
  have hPL : (P.map (algebraMap A L)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ L P hP hd
  refine ⟨(P.map (algebraMap A L)).comap σ, Ideal.comap_isPrime σ _, ?_⟩
  rw [Ideal.comap_comap, hσ]
  exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) L hP hd

variable (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.mem_homogeneousPart_iff (P : Ideal A) (a : A) :
    a ∈ (P.homogeneousCore 𝒜).toIdeal ↔ ∀ j, (decompose 𝒜 a j : A) ∈ P := by
  constructor
  · intro h j
    exact Ideal.toIdeal_homogeneousCore_le 𝒜 P ((P.homogeneousCore 𝒜).isHomogeneous j h)
  · intro h
    classical
    rw [← sum_support_decompose 𝒜 a]
    refine Ideal.sum_mem _ fun j _ => ?_
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨j, SetLike.coe_mem _⟩ (h j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_component_not_mem {P : Ideal A} {a : A} (ha : a ∉ P) : ∃ j, (decompose 𝒜 a j : A) ∉ P := by
  classical
  by_contra h
  push_neg at h
  exact ha (by rw [← sum_support_decompose 𝒜 a]; exact Ideal.sum_mem _ fun j _ => h j)

end

section
variable {A B : Type u} [CommRing A] [CommRing B] (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B)
  [GradedRing 𝒜] [GradedRing ℬ]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain (P : Ideal A) := AddMonoidAlgebra (A ⧸ P) ℤ

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField (P : Ideal A) := FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain (P : Ideal A) [P.IsPrime] : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) := NoZeroDivisors.to_isDomain _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap (P : Ideal A) : A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).comp ((AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap_eq_zero_iff (P : Ideal A) [P.IsPrime] (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P a = 0 ↔ a ∈ (P.homogeneousCore 𝒜).toIdeal := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain P
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.mem_homogeneousPart_iff]
  show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) _ = 0 ↔ _
  rw [← map_zero (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)), (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).eq_iff]
  constructor
  · intro h j
    have := congrArg (fun x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P => x.coeff j) h
    simp only [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using this
  · intro h
    apply AddMonoidAlgebra.coeff_injective
    ext j
    simp only [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h j)]
    simp

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitCharacter (P : Ideal A) : Multiplicative ℤ →* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P where
  toFun n := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.single (-(Multiplicative.toAdd n)) 1)
  map_one' := by
    simp only [toAdd_one, neg_zero]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' x y := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, toAdd_mul, neg_add, mul_one]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit (P : Ideal A) : AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
  (AddMonoidAlgebra.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitCharacter P)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit_single (P : Ideal A) (i : ℤ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P (AddMonoidAlgebra.single i c) = c * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.single (-i) 1) := by
  show AddMonoidAlgebra.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitCharacter P) (AddMonoidAlgebra.single i c) = _
  rw [AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.memSpecImage_of_homogeneousPart (ρ : A →+* B) (hρ : ∀ m a, a ∈ 𝒜 m → ρ a ∈ ℬ m) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HasLocalSections ρ) (P : Ideal A) [hP : P.IsPrime]
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ (P.homogeneousCore 𝒜).toIdeal) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ P := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain P
  obtain ⟨a, ha, σ, hσ⟩ := hL _ (Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) hP) h
  have hψa : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P a) := isUnit_iff_ne_zero.mpr fun h0 => ha ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap_eq_zero_iff 𝒜 P a).mp h0)
  let β : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P := (IsLocalization.Away.lift a hψa).comp σ
  have hβ : ∀ x, β (ρ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap 𝒜 P x := by
    intro x
    show IsLocalization.Away.lift a hψa (σ (ρ x)) = _
    rw [← RingHom.comp_apply σ ρ, hσ]
    exact IsLocalization.lift_eq _ _
  let β2 : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P).comp ((AddMonoidAlgebra.mapRingHom ℤ β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction ℬ))
  let ι : A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
    (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).comp (AddMonoidAlgebra.singleZeroRingHom.comp (Ideal.Quotient.mk P))
  have key : ∀ x, β2 (ρ x) = ι x := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x =>
      obtain ⟨x, hx⟩ := x
      rename_i i
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit P (AddMonoidAlgebra.mapRingHom ℤ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction ℬ (ρ x))) = ι x
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem ℬ (hρ i x hx), AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalOrbit_single, hβ]
      show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 x)) * _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem 𝒜 hx, AddMonoidAlgebra.mapRingHom_single, ← map_mul, AddMonoidAlgebra.single_mul_single,
        add_neg_cancel, mul_one]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have : (RingHom.ker β2).IsPrime := RingHom.ker_isPrime β2
  refine ⟨RingHom.ker β2, inferInstance, ?_⟩
  ext x
  rw [Ideal.mem_comap, RingHom.mem_ker, key]
  show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.single 0 (Ideal.Quotient.mk P x)) = 0 ↔ _
  rw [← map_zero (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)), (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).eq_iff,
    AddMonoidAlgebra.single_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_in_image (ρ : A →+* B) (hρ : ∀ m a, a ∈ 𝒜 m → ρ a ∈ ℬ m) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HasLocalSections ρ) (P : Ideal A) [hP : P.IsPrime]
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ P) : ∃ (l : ℤ) (s : A), s ∈ 𝒜 l ∧ s ∉ P ∧ ∀ P' : Ideal A, P'.IsPrime → s ∉ P' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage ρ P' := by
  obtain ⟨a, ha, σ, hσ⟩ := hL P hP h
  obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_component_not_mem 𝒜 ha
  refine ⟨j, _, SetLike.coe_mem _, hj, fun P' hP' hs => ?_⟩
  by_contra hn
  have hc : (P'.homogeneousCore 𝒜).toIdeal.IsPrime := Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) hP'
  have hac : a ∈ (P'.homogeneousCore 𝒜).toIdeal := by
    by_contra hac
    exact hn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.memSpecImage_of_homogeneousPart 𝒜 ℬ ρ hρ hL P' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.memSpecImage_of_section σ hσ _ hac))
  exact hs (Ideal.toIdeal_homogeneousCore_le 𝒜 P' ((P'.homogeneousCore 𝒜).isHomogeneous j hac))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
