import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalPointConditions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {F : Type u} [Field F] {r : ℕ}

theorem laurentMonomial_zero_exponent (p : F) (γ : Fin r → F) : laurentMonomial p γ 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add_of_ne_zero {p : F} {γ : Fin r → F} (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) (q q' : ℤ × (Fin r → ℤ)) :
    laurentMonomial p γ (q + q') = laurentMonomial p γ q * laurentMonomial p γ q' := by
  simp only [laurentMonomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add₀ hp, zpow_add₀ (hγ _), Finset.prod_mul_distrib]
  ring

theorem laurentMonomial_neg (p : F) (γ : Fin r → F) (q : ℤ × (Fin r → ℤ)) : laurentMonomial p γ (-q) = (laurentMonomial p γ q)⁻¹ := by
  simp only [laurentMonomial, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, zpow_neg, mul_inv, Finset.prod_inv_distrib]

theorem laurentMonomial_nsmul {p : F} {γ : Fin r → F} (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) (n : ℕ) (q : ℤ × (Fin r → ℤ)) :
    laurentMonomial p γ (n • q) = laurentMonomial p γ q ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero_exponent, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add_of_ne_zero hp hγ, ih, pow_succ]

theorem laurentMonomial_uniformizer (p : F) (γ : Fin r → F) : laurentMonomial p γ ((1 : ℤ), (0 : Fin r → ℤ)) = p := by simp [laurentMonomial]
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

theorem exists_unit_mul_uniformizer_pow_of_le_one (L : DiscreteSubfieldOver g B) : ∀ (N : ℕ) (c : L.E), c ≠ 0 → L.valuation c ≤ 1 → L.valuation L.subfieldUniformizer ^ N < L.valuation c →
    ∃ (u : L.E) (n : ℕ), L.valuation u = 1 ∧ c = u * L.subfieldUniformizer ^ n
  | 0, c, _, h1, h2 => absurd h2 (by rw [pow_zero]; exact not_lt.2 h1)
  | N + 1, c, hc, h1, h2 => by
    rcases h1.lt_or_eq with hlt | heq
    · obtain ⟨y, -, hy1, hxy⟩ := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.unif (vk := L.valuation) c trivial hlt
      have hxy' : c = L.subfieldUniformizer * y := hxy
      subst hxy'
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hc
      have h3 : L.valuation L.subfieldUniformizer ^ N < L.valuation y := by
        rw [map_mul, pow_succ'] at h2
        exact lt_of_mul_lt_mul_left h2 zero_le
      obtain ⟨u, n, hu, rfl⟩ := exists_unit_mul_uniformizer_pow_of_le_one L N y hy0 hy1 h3
      exact ⟨u, n + 1, hu, by rw [pow_succ]; ring⟩
    · exact ⟨c, 0, heq, by simp⟩

theorem exists_unit_mul_uniformizer_zpow (L : DiscreteSubfieldOver g B) (c : L.E) (hc : c ≠ 0) : ∃ (u : L.E) (n : ℤ), L.valuation u = 1 ∧ c = u * L.subfieldUniformizer ^ n := by
  have hπ1 : L.valuation L.subfieldUniformizer < 1 := L.lt
  have key : ∀ c : L.E, c ≠ 0 → L.valuation c ≤ 1 → ∃ (u : L.E) (n : ℕ), L.valuation u = 1 ∧ c = u * L.subfieldUniformizer ^ n := by
    intro c hc h1
    have hpos : 0 < L.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hπ1
    exact exists_unit_mul_uniformizer_pow_of_le_one L N c hc h1 hN
  rcases le_total (L.valuation c) 1 with h1 | h1
  · obtain ⟨u, n, hu, rfl⟩ := key c hc h1
    exact ⟨u, n, hu, by rw [zpow_natCast]⟩
  · have h2 : L.valuation c⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h1
    obtain ⟨u, n, hu, h⟩ := key c⁻¹ (inv_ne_zero hc) h2
    refine ⟨u⁻¹, -n, by rw [map_inv₀, hu, inv_one], ?_⟩
    rw [zpow_neg, zpow_natCast, ← mul_inv, ← h, inv_inv]
end

theorem exists_fg_addSubmonoid_eq_nonneg (n : ℕ) : ∃ N : AddSubmonoid (Fin n → ℤ), N.FG ∧ ∀ w, w ∈ N ↔ ∀ i, 0 ≤ w i := by
  classical
  refine ⟨AddSubmonoid.closure (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)), (AddSubmonoid.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩,
    fun w => ⟨fun hw => ?_, fun h => ?_⟩⟩
  · induction hw using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro j
      show 0 ≤ (Pi.single i 1 : Fin n → ℤ) j
      rw [Pi.single_apply]
      split_ifs <;> simp
    | zero => intro i; exact le_rfl
    | add x y _ _ hx hy => intro i; exact add_nonneg (hx i) (hy i)
  · have hw : w = ∑ i, (w i).toNat • (Pi.single i 1 : Fin n → ℤ) := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
      rw [Finset.sum_ite_eq]
      simp [Int.toNat_of_nonneg (h j)]
    rw [hw]
    exact sum_mem fun i _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g} {P : LocalData X} (D : MonomialData X.L) (co : LogCoordChoice P)

def weightShift (q : ℤ × (Fin D.r → ℤ)) (i : Fin co.C.r) : ℤ := 3 * (P.e : ℤ) * D.ℓ0 q * (co.μ i : ℤ)

def projFirstCoords (p : ℤ × (Fin (D.r + co.C.r) → ℤ)) : ℤ × (Fin D.r → ℤ) := (p.1, fun i => p.2 (Fin.castAdd _ i))

theorem mem_sharpCone_iff {p : ℤ × (Fin (D.r + co.C.r) → ℤ)} :
    p ∈ sharpMonoid D co ↔ D.monomial (projFirstCoords D co p) ∈ X.ξ ∧ ∀ i, 0 ≤ p.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co p) i := Iff.rfl

def exponentShiftHom : (ℤ × (Fin D.r → ℤ)) × (Fin co.C.r → ℤ) →+ ℤ × (Fin (D.r + co.C.r) → ℤ) where
  toFun x := (x.1.1, Fin.append x.1.2 (fun i => x.2 i - weightShift D co x.1 i))
  map_zero' := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right, weightShift]
  map_add' x y := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.append_right, weightShift, Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add]
      ring

theorem latticeShear_apply (x : (ℤ × (Fin D.r → ℤ)) × (Fin co.C.r → ℤ)) :
    exponentShiftHom D co x = (x.1.1, Fin.append x.1.2 (fun i => x.2 i - weightShift D co x.1 i)) := rfl

theorem latticeProj_latticeShear (x : (ℤ × (Fin D.r → ℤ)) × (Fin co.C.r → ℤ)) : projFirstCoords D co (exponentShiftHom D co x) = x.1 := by
  refine Prod.ext rfl (funext fun i => ?_)
  show Fin.append x.1.2 (fun i => x.2 i - weightShift D co x.1 i) (Fin.castAdd _ i) = x.1.2 i
  exact Fin.append_left _ _ i

theorem latticeShear_snd_natAdd (x : (ℤ × (Fin D.r → ℤ)) × (Fin co.C.r → ℤ)) (i : Fin co.C.r) :
    (exponentShiftHom D co x).2 (Fin.natAdd _ i) = x.2 i - weightShift D co x.1 i := by
  show Fin.append x.1.2 (fun i => x.2 i - weightShift D co x.1 i) (Fin.natAdd _ i) = _
  exact Fin.append_right _ _ i

theorem latticeShear_latticeProj (p : ℤ × (Fin (D.r + co.C.r) → ℤ)) :
    exponentShiftHom D co (projFirstCoords D co p, fun i => p.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co p) i) = p := by
  refine Prod.ext rfl (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun (congrArg Prod.snd (latticeProj_latticeShear D co (projFirstCoords D co p, fun i => p.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co p) i))) i
  · rw [latticeShear_snd_natAdd]
    ring

theorem latticeProj_add (p p' : ℤ × (Fin (D.r + co.C.r) → ℤ)) : projFirstCoords D co (p + p') = projFirstCoords D co p + projFirstCoords D co p' := rfl

theorem latticeProj_nsmul (n : ℕ) (p : ℤ × (Fin (D.r + co.C.r) → ℤ)) : projFirstCoords D co (n • p) = n • projFirstCoords D co p := rfl

theorem shiftWeight_add (q q' : ℤ × (Fin D.r → ℤ)) (i : Fin co.C.r) : weightShift D co (q + q') i = weightShift D co q i + weightShift D co q' i := by
  simp only [weightShift, map_add]; ring

theorem shiftWeight_nsmul (n : ℕ) (q : ℤ × (Fin D.r → ℤ)) (i : Fin co.C.r) : weightShift D co (n • q) i = n * weightShift D co q i := by
  rw [weightShift, map_nsmul, nsmul_eq_mul, weightShift]; ring
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
