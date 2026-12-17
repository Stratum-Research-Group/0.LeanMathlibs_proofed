import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricFormPreservation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul ha (isUnitIn_inv hb)

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem one_mem_laurentMonomials (G : Set K) : (1 : K) ∈ laurentMonomials G :=
  ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, one_ne_zero, by simp⟩

theorem mul_mem_laurentMonomials {G : Set K} {a b : K} (ha : a ∈ laurentMonomials G) (hb : b ∈ laurentMonomials G) : a * b ∈ laurentMonomials G := by
  obtain ⟨n₁, hn₁, d₁, hd₁, h₁, rfl⟩ := ha
  obtain ⟨n₂, hn₂, d₂, hd₂, h₂, rfl⟩ := hb
  exact ⟨n₁ * n₂, Submonoid.mul_mem _ hn₁ hn₂, d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, mul_ne_zero h₁ h₂,
    by rw [div_mul_div_comm]⟩

theorem div_mem_laurentMonomials {G : Set K} {a b : K} (ha : a ∈ laurentMonomials G) (hb : b ∈ laurentMonomials G) (hb0 : b ≠ 0) : a / b ∈ laurentMonomials G := by
  obtain ⟨n₁, hn₁, d₁, hd₁, h₁, rfl⟩ := ha
  obtain ⟨n₂, hn₂, d₂, hd₂, h₂, rfl⟩ := hb
  have hn₂0 : n₂ ≠ 0 := fun h => hb0 (by rw [h, zero_div])
  refine ⟨n₁ * d₂, Submonoid.mul_mem _ hn₁ hd₂, d₁ * n₂, Submonoid.mul_mem _ hd₁ hn₂, mul_ne_zero h₁ hn₂0, ?_⟩
  field_simp

theorem mem_laurentMonomials_of_mem_closure {G : Set K} {x : K} (hx : x ∈ Submonoid.closure G) : x ∈ laurentMonomials G :=
  ⟨x, hx, 1, Submonoid.one_mem _, one_ne_zero, by simp⟩

theorem exists_isUnitIn_mul_laurentMonomial_of_mem_closure {R₁ : Subalgebra k K} {G G₁ : Set K}
    (hG : ∀ g ∈ G₁, ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ g = u * χ) {y : K} (hy : y ∈ Submonoid.closure G₁) :
    ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ y = u * χ := by
  induction hy using Submonoid.closure_induction with
  | mem x hx => exact hG x hx
  | one => exact ⟨1, 1, isUnitIn_one R₁, one_mem_laurentMonomials G, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u₁, χ₁, hu₁, hχ₁, rfl⟩ := hx
    obtain ⟨u₂, χ₂, hu₂, hχ₂, rfl⟩ := hy
    exact ⟨u₁ * u₂, χ₁ * χ₂, isUnitIn_mul hu₁ hu₂, mul_mem_laurentMonomials hχ₁ hχ₂, by ring⟩

theorem exists_isUnitIn_mul_laurentMonomial_of_mem {R₁ : Subalgebra k K} {G G₁ : Set K}
    (hG : ∀ g ∈ G₁, ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ g = u * χ) {x : K} (hx : x ∈ laurentMonomials G₁) :
    ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ x = u * χ := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hx
  obtain ⟨u₁, χ₁, hu₁, hχ₁, rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem_closure hG hn
  obtain ⟨u₂, χ₂, hu₂, hχ₂, rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem_closure hG hd
  have hχ₂0 : χ₂ ≠ 0 := fun h => hd0 (by rw [h, mul_zero])
  refine ⟨u₁ / u₂, χ₁ / χ₂, isUnitIn_div hu₁ hu₂, div_mem_laurentMonomials hχ₁ hχ₂ hχ₂0, ?_⟩
  have := hu₂.2.1
  field_simp

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def unitDenominatorFractions (C R' : Subalgebra k K) : Set K := {x | ∃ S ∈ C, ∃ T ∈ C, IsUnitIn R' T ∧ x = S / T}

theorem mem_unitDenominatorFractions_of_mem {C R' : Subalgebra k K} {x : K} (hx : x ∈ C) : x ∈ unitDenominatorFractions C R' :=
  ⟨x, hx, 1, C.one_mem, isUnitIn_one R', by simp⟩

theorem add_mem_unitDenominatorFractions {C R' : Subalgebra k K} {x y : K} (hx : x ∈ unitDenominatorFractions C R') (hy : y ∈ unitDenominatorFractions C R') : x + y ∈ unitDenominatorFractions C R' := by
  obtain ⟨S₁, hS₁, T₁, hT₁, hU₁, rfl⟩ := hx
  obtain ⟨S₂, hS₂, T₂, hT₂, hU₂, rfl⟩ := hy
  refine ⟨S₁ * T₂ + S₂ * T₁, C.add_mem (C.mul_mem hS₁ hT₂) (C.mul_mem hS₂ hT₁), T₁ * T₂, C.mul_mem hT₁ hT₂,
    isUnitIn_mul hU₁ hU₂, ?_⟩
  have := hU₁.2.1; have := hU₂.2.1
  field_simp

theorem mul_mem_unitDenominatorFractions {C R' : Subalgebra k K} {x y : K} (hx : x ∈ unitDenominatorFractions C R') (hy : y ∈ unitDenominatorFractions C R') : x * y ∈ unitDenominatorFractions C R' := by
  obtain ⟨S₁, hS₁, T₁, hT₁, hU₁, rfl⟩ := hx
  obtain ⟨S₂, hS₂, T₂, hT₂, hU₂, rfl⟩ := hy
  exact ⟨S₁ * S₂, C.mul_mem hS₁ hS₂, T₁ * T₂, C.mul_mem hT₁ hT₂, isUnitIn_mul hU₁ hU₂, by rw [div_mul_div_comm]⟩

theorem mem_unitDenominatorFractions_of_mem_adjoin {C R' : Subalgebra k K} {X : Set K} (hX : X ⊆ unitDenominatorFractions C R') {x : K} (hx : x ∈ Algebra.adjoin k X) :
    x ∈ unitDenominatorFractions C R' := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hX hx
  | algebraMap r => exact mem_unitDenominatorFractions_of_mem (C.algebraMap_mem r)
  | add x y _ _ hx hy => exact add_mem_unitDenominatorFractions hx hy
  | mul x y _ _ hx hy => exact mul_mem_unitDenominatorFractions hx hy

end

theorem isLocalToricFormTrans (k : Type u) [CommRing k] : IsLocalToricFormTrans k := by
  intro K' _ _ π₁ π' B₀ R₁ R' G G₁ hle hU hM1 hG1 hM'
  set C := adjoinLaurentMonomials B₀ G R' with hC
  have hC1 : adjoinLaurentMonomials B₀ G R₁ ≤ C := Algebra.adjoin_mono
    (Set.union_subset_union_right _ (Set.inter_subset_inter_right _ (fun x hx => hle hx)))
  have hR₁ : ∀ x ∈ R₁, x ∈ unitDenominatorFractions C R' := by
    intro x hx
    obtain ⟨s, hs, t, ht, htU, rfl⟩ := hM1.1 x hx
    exact ⟨s, hC1 hs, t, hC1 ht, hU t htU, rfl⟩
  have hgen : ((R₁ : Set K') ∪ (laurentMonomials G₁ ∩ (R' : Set K'))) ⊆ unitDenominatorFractions C R' := by
    rintro x (hx | ⟨hx, hxR⟩)
    · exact hR₁ x hx
    · obtain ⟨V, χ, hV, hχ, rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem hG1 hx
      have hχR : χ ∈ R' := by
        have : χ = V⁻¹ * (V * χ) := by rw [← mul_assoc, inv_mul_cancel₀ hV.2.1, one_mul]
        rw [this]; exact R'.mul_mem (hle hV.2.2) hxR
      have hχC : χ ∈ C := Algebra.subset_adjoin (Or.inr ⟨hχ, hχR⟩)
      exact mul_mem_unitDenominatorFractions (hR₁ V hV.1) (mem_unitDenominatorFractions_of_mem hχC)
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨s, hs, t, ht, htU, rfl⟩ := hM'.1 f hf
    obtain ⟨S₁, hS₁, T₁, hT₁, hU₁, rfl⟩ := mem_unitDenominatorFractions_of_mem_adjoin hgen hs
    obtain ⟨S₂, hS₂, T₂, hT₂, hU₂, hst⟩ := mem_unitDenominatorFractions_of_mem_adjoin hgen ht
    have hS₂U : IsUnitIn R' S₂ := by
      have : S₂ = t * T₂ := by rw [hst]; field_simp [hU₂.2.1]
      rw [this]; exact isUnitIn_mul htU hU₂
    refine ⟨S₁ * T₂, C.mul_mem hS₁ hT₂, T₁ * S₂, C.mul_mem hT₁ hS₂, isUnitIn_mul hU₁ hS₂U, ?_⟩
    rw [hst]
    have := hU₁.2.1; have := hU₂.2.1; have := hS₂U.2.1
    field_simp
  · obtain ⟨u, χ₁, hu, hχ₁, rfl⟩ := hM'.2 m hm
    obtain ⟨V, χ, hV, hχ, rfl⟩ := exists_isUnitIn_mul_laurentMonomial_of_mem hG1 hχ₁
    exact ⟨u * V, χ, isUnitIn_mul hu (hU V hV), hχ, by ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
