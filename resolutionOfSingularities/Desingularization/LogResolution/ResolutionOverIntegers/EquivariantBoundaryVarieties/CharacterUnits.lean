import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
universe u
variable {k : Type u} [CommRing k] {j : ℕ}

def characterUnits (l : Fin j → ℤ) : (Fin j → kˣ) →* kˣ where
  toFun t := ∏ i, t i ^ l i
  map_one' := by simp
  map_mul' t t' := by simp [mul_zpow, Finset.prod_mul_distrib]

def character (l : Fin j → ℤ) : (Fin j → kˣ) →* k := (Units.coeHom k).comp (characterUnits l)

theorem character_apply (l : Fin j → ℤ) (t : Fin j → kˣ) : character l t = ((characterUnits l t : kˣ) : k) := rfl

theorem characterUnits_zero (t : Fin j → kˣ) : characterUnits (0 : Fin j → ℤ) t = 1 := by simp [characterUnits]

theorem characterUnits_add (l l' : Fin j → ℤ) (t : Fin j → kˣ) : characterUnits (l + l') t = characterUnits l t * characterUnits l' t := by
  simp [characterUnits, zpow_add, Finset.prod_mul_distrib]

theorem characterUnits_inv (l : Fin j → ℤ) (t : Fin j → kˣ) : characterUnits l t⁻¹ = (characterUnits l t)⁻¹ := map_inv (characterUnits l) t

theorem exists_zpow_ne_one [IsDomain k] [Infinite kˣ] (n : ℤ) (hn : n ≠ 0) : ∃ u : kˣ, u ^ n ≠ 1 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hm : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hall : ∀ u : kˣ, (u : k) ^ n.natAbs = 1 := by
    intro u
    have e : u ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with e | e
      · have := h u; rw [e, zpow_natCast] at this; exact this
      · have := h u; rw [e, zpow_neg, zpow_natCast, inv_eq_one] at this; exact this
    have := congrArg (fun v : kˣ => (v : k)) e
    simpa using this
  have hp : (Polynomial.X ^ n.natAbs - Polynomial.C (1 : k)) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  have hS := Polynomial.finite_setOfPred_isRoot hp
  apply Set.infinite_univ (α := kˣ)
  refine (hS.preimage (f := fun u : kˣ => (u : k)) (Units.val_injective.injOn)).subset ?_
  intro u _
  simp [Polynomial.IsRoot, hall u]

theorem infinite_units_of_isDiscreteValuationRing [IsDomain k] [IsDiscreteValuationRing k] [CharZero k] : Infinite kˣ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible k
  have hm : ϖ ∈ IsLocalRing.maximalIdeal k := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hu : ∀ n : ℕ, IsUnit (1 + (n : k) * ϖ) := by
    intro n
    refine (IsLocalRing.notMem_maximalIdeal).1 fun h => ?_
    have h1 : (1 : k) ∈ IsLocalRing.maximalIdeal k := by
      have := Ideal.sub_mem _ h (Ideal.mul_mem_left _ (n : k) hm)
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal k).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  refine Infinite.of_injective (fun n : ℕ => (hu n).unit) fun a b e => ?_
  have e2 : (1 + (a : k) * ϖ) = 1 + (b : k) * ϖ := congrArg (fun u : kˣ => (u : k)) e
  have e3 : (a : k) = b := mul_right_cancel₀ hϖ.ne_zero (add_left_cancel e2)
  exact_mod_cast e3

theorem character_injective [IsDomain k] [Infinite kˣ] : Function.Injective (character : (Fin j → ℤ) → (Fin j → kˣ) →* k) := by
  intro l l' h
  funext i
  by_contra hne
  obtain ⟨u, hu⟩ := exists_zpow_ne_one (k := k) (l i - l' i) (sub_ne_zero.2 hne)
  have e : ∀ m : Fin j → ℤ, characterUnits m (Pi.mulSingle i u) = u ^ m i := by
    intro m
    simp only [characterUnits, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Fintype.prod_eq_single i (fun x hx => by rw [Pi.mulSingle_eq_of_ne hx, one_zpow])]
    simp
  have h1 := congrArg (fun f : (Fin j → kˣ) →* k => f (Pi.mulSingle i u)) h
  simp only [character_apply, e] at h1
  have h2 : u ^ l i = u ^ l' i := Units.ext h1
  apply hu
  rw [zpow_sub, h2, mul_inv_cancel]

theorem exists_smul_mem_of_sum_character_smul_mem [IsDomain k] [Infinite kˣ] {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (s : Finset (Fin j → ℤ)) (y : (Fin j → ℤ) → V) (h : ∀ t : Fin j → kˣ, ∑ l ∈ s, character l t • y l ∈ W) :
    ∀ l0 ∈ s, ∃ δ : k, δ ≠ 0 ∧ δ • y l0 ∈ W := by
  classical
  induction s using Finset.strongInduction generalizing y with
  | H s ih =>
  intro l0 hl0
  by_cases hex : ∃ l1 ∈ s, l1 ≠ l0
  · obtain ⟨l1, hl1, hne⟩ := hex
    have hchi : character (k := k) l1 ≠ character l0 := fun e => hne (character_injective e)
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hchi
    set y' : (Fin j → ℤ) → V := fun l => (character l u - character l1 u) • y l with hy'
    have h' : ∀ t : Fin j → kˣ, ∑ l ∈ s.erase l1, character l t • y' l ∈ W := by
      intro t
      have e : ∑ l ∈ s.erase l1, character l t • y' l =
          ∑ l ∈ s, character l (u * t) • y l - character l1 u • ∑ l ∈ s, character l t • y l := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_erase s (f := fun l => character l t • y' l) (by simp [hy'])]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hy', map_mul, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [e]
      exact W.sub_mem (h (u * t)) (W.smul_mem _ (h t))
    obtain ⟨δ, hδ, hW⟩ := ih (s.erase l1) (Finset.erase_ssubset hl1) y' h' l0
      (Finset.mem_erase.2 ⟨fun e => hne e.symm, hl0⟩)
    refine ⟨δ * (character l0 u - character l1 u), mul_ne_zero hδ (sub_ne_zero.2 fun e => hu e.symm), ?_⟩
    rw [mul_smul]
    exact hW
  · push Not at hex
    refine ⟨1, one_ne_zero, ?_⟩
    have := h 1
    rw [Finset.sum_eq_single l0 (fun l hl hne => absurd (hex l hl) hne) (fun h => absurd hl0 h)] at this
    simpa [character_apply, characterUnits] using this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
