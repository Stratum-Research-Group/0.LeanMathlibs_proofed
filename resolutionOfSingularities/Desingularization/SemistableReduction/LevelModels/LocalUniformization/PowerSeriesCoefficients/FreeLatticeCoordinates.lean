import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificChartMonoid
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
universe u

variable {k : Type u} [Field k] {r c M m : ℕ}

def indicatorNonFree (g : Fin M → k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c := ((0 : Fin r → ℤ), fun j => if j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) then 0 else 1, (0 : ℤ))

def baseVertexCharacter (t0 : Fin r → kˣ) (w : kˣ) (o : Option (Fin c)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ Additive kˣ where
  toFun x := Additive.ofMul ((∏ i, t0 i ^ x.1 i) * w ^ (o.elim (0 : ℤ) fun j => x.2.1 j))
  map_zero' := by cases o <;> simp
  map_add' x y := by
    rw [← ofMul_mul]; congr 1
    cases o with
    | none => simp [zpow_add, Finset.prod_mul_distrib]
    | some j =>
      simp only [Option.elim, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
      exact mul_mul_mul_comm _ _ _ _

theorem baseVertexCharacter_apply (t0 : Fin r → kˣ) (w : kˣ) (o : Option (Fin c)) (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) :
    Additive.toMul (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.baseVertexCharacter t0 w o x) = (∏ i, t0 i ^ x.1 i) * w ^ (o.elim (0 : ℤ) fun j => x.2.1 j) := rfl

section
variable (wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ) (g : Fin M → k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) (q : ℤ) (hM : 0 < M) {r' : ℕ} (ι : (Fin r' → ℤ) ≃+ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g))

def freeLatticeCoords : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ (Fin r' → ℤ) where
  toFun x := ι.symm ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM x, fun _ hi => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_coord_eq_zero wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM x hi⟩
  map_zero' := by rw [← ι.symm.map_zero]; congr 1; exact Subtype.ext (map_zero _)
  map_add' x y := by rw [← ι.symm.map_add]; congr 1; exact Subtype.ext (map_add _ _ _)

theorem equiv_freeLatticeCoords_eq_projFreeLattice (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) : ((ι (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.freeLatticeCoords wt g q hM ι x) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM x := by
  simp [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.freeLatticeCoords]

theorem freeLatticeCoords_coe_equiv (z : Fin r' → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.freeLatticeCoords wt g q hM ι ((ι z : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = z := by
  show ι.symm ⟨_, _⟩ = z
  rw [show (⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM ((ι z : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c), fun _ hi => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_coord_eq_zero wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM _ hi⟩ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) = ι z
    from Subtype.ext (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_eq_self wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM (ι z).2)]
  exact ι.symm_apply_apply z

theorem equiv_freeLatticeCoords_of_mem_freeLattice {x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} (hx : ∀ i ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g), x.2.1 i = 0) : ((ι (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.freeLatticeCoords wt g q hM ι x) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = x := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.equiv_freeLatticeCoords_eq_projFreeLattice, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_eq_self wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM hx]

end

section
variable {vk : Valuation k NNReal} {r' m' : ℕ} {tT : Fin m' → Fin r' → kˣ} {S' : Finset (k × (Fin r' → ℤ))}

theorem generatedByPolytopeMonoidAnd_pairMul {y y' : k × (Fin r' → ℤ)} (h : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' y) (h' : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' y') : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul y y') := by
  obtain ⟨n, p, hp, h1, h2⟩ := h
  obtain ⟨n', p', hp', h1', h2'⟩ := h'
  refine ⟨n + n', Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul p p', Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hp hp', ?_, ?_⟩
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul, h1, h1', Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul, h2, h2', Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem generatedByPolytopeMonoidAnd_one : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' ((1 : k), (0 : Fin r' → ℤ)) := ⟨0, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, by simp, by simp⟩

theorem generatedByPolytopeMonoidAnd_const_mul {y : k × (Fin r' → ℤ)} (h : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' y) {u : k} (hu : vk u ≤ 1) : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' (u * y.1, y.2) := by
  obtain ⟨n, p, hp, h1, h2⟩ := h
  exact ⟨n, (u * p.1, p.2), by simpa [mul_comm] using Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.integral_mul_mem_polytopeMonoid hp hu, by rw [h1]; ring, h2⟩

theorem generatedByPolytopeMonoidAnd_of_mem {σ : k × (Fin r' → ℤ)} (hσ : σ ∈ S') : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' σ :=
  ⟨fun s => if s = σ then 1 else 0, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, by simp [pow_ite, Finset.prod_ite_eq', hσ],
    by simp [ite_smul, Finset.sum_ite_eq', hσ]⟩

theorem generatedByPolytopeMonoidAnd_of_mem_polytopeMonoid {p : k × (Fin r' → ℤ)} (hp : p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk tT) : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT S' p := ⟨0, p, hp, by simp, by simp⟩

end

theorem exists_weightRepresentatives_div_mem_extendedExponentMonoid {vk : Valuation k NNReal} {t : Fin m → Fin r → kˣ} (S₀ : Finset (k × (Fin r → ℤ))) (wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ)
    (hS : ∀ s ∈ S₀, s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t ∧ s.1 ≠ 0) (hgen : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByIntegralConstantsAnd vk S₀ q) (hw0 : wt (0, 0, 1) ≠ 0) {l : ℤ}
    {x : k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hl : wt x.2 = l) :
    ∃ σ ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.weightRepresentatives S₀ wt l, (x.1 / σ.1, x.2 - σ.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c := by
  obtain ⟨s, hs, u, v, n, hu0, hu, -, -, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_weightRepresentative_mul_monomial S₀ wt hS hgen hw0 hx hl
  refine ⟨s, hs, ?_⟩
  have hs0 : s.1 ≠ 0 := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_extendedExponentMonoid_of_mem_weightRepresentatives S₀ wt hS l hs).1.1
  have e : ((x.1 / s.1, x.2 - s.2) : k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = (u * (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.monomial (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.generators S₀ c) v n).1, (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.monomial (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.generators S₀ c) v n).2) := by
    refine Prod.ext ?_ ?_
    · simp only; rw [h1]; field_simp
    · simp only; rw [h2]; abel
  rw [e]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.const_mul_mem_extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.monomial_mem_extendedExponentMonoid S₀ hS v n) hu0 hu

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
