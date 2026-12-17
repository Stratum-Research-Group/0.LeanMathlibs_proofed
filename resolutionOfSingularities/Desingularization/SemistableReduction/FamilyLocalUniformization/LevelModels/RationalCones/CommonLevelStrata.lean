import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StrataComplexOfVertical
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.SemistableRefinement
import Desingularization.SemistableReduction.LevelModels.RationalCones.ConeComplexIndexing
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

def ExistsCommonLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) → ∀ L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i),
    ∃ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), (∀ i, L₁ i ≤ L₂ i) ∧ (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) ∧
      ∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L₂ i) (V i) ∧ ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel (L₂ i) R

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem exists_isConicalPolyhedralComplex_strata {K : Type u} [Field K] [Algebra g.Eb K] (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p]
    (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) (L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V)
    (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L₂ V) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K)
    (hGL : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L₂ R) :
    ∃ (n : ℕ) (st : Fin n → Subalgebra g.vE.integer K) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)),
      Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm ∧ Function.Injective st ∧
      (∀ j, st j ∈ V ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (st j) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g (st j) = st j) ∧
      (∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ j, st j = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) ∧
      (∀ j, (∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j),
          ev j (m * m') = ev j m + ev j m' ∧ (ev j m = ev j m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (st j) (m / m'))) ∧
        (∀ φ, ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∃ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), φ = ev j m - ev j m') ∧
        (∀ φ, (∀ w ∈ Vc j, 0 ≤ φ w) ↔ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ev j m = φ) ∧
        ℓ j = ev j (L₂.incl L₂.formUniformizer)) ∧
      (∀ j j', le j' j ↔ st j ≤ st j') ∧
      (∀ j j', le j' j → ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (st j), ∀ w, ev j m (gm j' j w) = ev j' m w) := by
  by_cases hne : ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isConicalPolyhedralComplex_strata_of_exists_isVertical p hSp hSD L₂ V hV s hF hGL hne
  · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j _ => j.elim0, fun j _ => j.elim0,
      fun j => j.elim0,
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0⟩,
      fun j => j.elim0, fun j => j.elim0, fun R hR hv => absurd ⟨R, hR, hv⟩ hne, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0⟩

def sigmaClass {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) :
    (b : Σ i, Fin (n i)) → K i → ((Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b) → ℤ) →+ ℤ)
  | ⟨i', j⟩ => if hh : i' = i then (by subst hh; exact ev i' j) else fun _ => 0

theorem sigmaClass_mk {h : ℕ} {K : Fin h → Type u} {n : Fin h → ℕ} {r : (i : Fin h) → Fin (n i) → ℕ}
    (ev : (i : Fin h) → (j : Fin (n i)) → K i → ((Fin (r i j) → ℤ) →+ ℤ)) (i : Fin h) (j : Fin (n i)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass ev i ⟨i, j⟩ = ev i j := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass; exact dif_pos rfl
end

theorem existsStrataComplexOfVertical_of_existsCommonLevel (hLA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrataComplexOfVertical.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG hv L₁
  classical
  obtain ⟨L₂₀, L₂, hL12, hL2, hLev⟩ := hLA p kk g h K V hF hV hG L₁
  have hs : ∀ i, Nonempty (Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L₂ i) (V i)) := fun i => hSp kk g (K i) (L₂ i) (V i) (hV i) (hLev i).1
  choose n st r Vc ℓ le gm evm hCC hinj hst hall hcell hle hcomp using fun i =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isConicalPolyhedralComplex_strata p hSp hSD (L₂ i) (V i) (hV i) (hs i).some (hF i) (hLev i).2
  let E : (Σ i, Fin (n i)) ≃ Fin (∑ i, n i) := finSigmaFinEquiv
  obtain ⟨i₀, R₀, hR₀, hv₀⟩ := hv
  obtain ⟨j₀, -⟩ := hall i₀ R₀ hR₀ hv₀
  let cS : (i : Fin h) → Subalgebra g.vE.integer (K i) → (Σ i, Fin (n i)) := fun i R =>
    if hh : R ∈ V i ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R then ⟨i, (hall i R hh.1 hh.2).choose⟩ else ⟨i₀, j₀⟩
  have hcS : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∀ j, (cS i R = ⟨i, j⟩ ↔ st i j = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) := by
    intro i R hR hvR j
    have hh : R ∈ V i ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R := ⟨hR, hvR⟩
    have h1 : cS i R = ⟨i, (hall i R hh.1 hh.2).choose⟩ := dif_pos hh
    have h2 := (hall i R hh.1 hh.2).choose_spec
    rw [h1]
    constructor
    · intro h3
      have : (hall i R hh.1 hh.2).choose = j := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
      rw [← this]; exact h2
    · intro h3
      rw [hinj i (h2.trans h3.symm)]
  have hcS' : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ j, cS i R = ⟨i, j⟩ ∧ st i j = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
    intro i R hR hvR
    obtain ⟨j, hj⟩ := hall i R hR hvR
    exact ⟨j, (hcS i R hR hvR j).2 hj, hj⟩
  have hcSst : ∀ i j, cS i (st i j) = ⟨i, j⟩ := fun i j =>
    (hcS i _ (hst i j).1 (hst i j).2.1 j).2 (hst i j).2.2.symm
  refine ⟨L₂₀, L₂, _, fun x => Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r (E.symm x), fun x => Vc (E.symm x).1 (E.symm x).2, fun x => ℓ (E.symm x).1 (E.symm x).2,
    fun y x => Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE le (E.symm y) (E.symm x), fun y x => Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap gm (E.symm y) (E.symm x), fun i R => E (cS i R),
    fun x => (E.symm x).1, fun i x => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i (E.symm x), hL12, hL2,
    (Desingularization.SemistableReduction.LevelSubrings.IsConeComplexIndexed.sigma (r := r) (V := Vc) (ℓ := ℓ) (le := le) (g := gm) hCC).comap E.symm, hLev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i R hR hvR
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    refine ⟨by simp only [Equiv.symm_apply_apply, hj], hjs ▸ (hst i j).1, hjs ▸ (hst i j).2.1, ?_⟩
    show E (cS i (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R)) = E (cS i R)
    rw [hj, ← hjs, hcSst]
  · intro i R hR R' hR' hvR hvR'
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    obtain ⟨j', hj', hjs'⟩ := hcS' i R' hR' hvR'
    rw [E.apply_eq_iff_eq, hj, hj', ← hjs, ← hjs']
    constructor
    · intro h3
      rw [eq_of_heq (Sigma.mk.inj_iff.1 h3).2]
    · intro h3
      rw [hinj i h3]
  · intro x
    exact ⟨st (E.symm x).1 (E.symm x).2, (hst _ _).1, (hst _ _).2.1, by
      show E (cS (E.symm x).1 (st (E.symm x).1 (E.symm x).2)) = x
      rw [hcSst]; exact E.apply_symm_apply x⟩
  · intro i R hR hvR
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    have hb : E.symm (E (cS i R)) = ⟨i, j⟩ := by rw [Equiv.symm_apply_apply, hj]
    let Q6 : (Σ i, Fin (n i)) → Prop := fun b =>
      (∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b (m * m') = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m + Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m' ∧
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (m / m'))) ∧
      (∀ φ : (Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b) → ℤ) →+ ℤ, ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∃ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
        φ = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m - Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m') ∧
      (∀ φ : (Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b) → ℤ) →+ ℤ, (∀ w ∈ Vc b.1 b.2, 0 ≤ φ w) ↔
        ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m = φ) ∧
      ℓ b.1 b.2 = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b ((L₂ i).incl (L₂ i).formUniformizer)
    have hQ : Q6 ⟨i, j⟩ := by
      show _ ∧ _ ∧ _ ∧ _
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass_mk, ← hjs]
      exact hcell i j
    show Q6 (E.symm (E (cS i R)))
    rw [hb]; exact hQ
  · intro i x x' hx hx'
    have hsig : ∀ b : (Σ i, Fin (n i)), b.1 = i → ∃ j, b = ⟨i, j⟩ := by
      rintro ⟨i1, j⟩ rfl; exact ⟨j, rfl⟩
    obtain ⟨j, hjx⟩ := hsig _ hx
    obtain ⟨j', hjx'⟩ := hsig _ hx'
    have hx2 : x = E ⟨i, j⟩ := by rw [← hjx, E.apply_symm_apply]
    have hx2' : x' = E ⟨i, j'⟩ := by rw [← hjx', E.apply_symm_apply]
    show Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE le (E.symm x') (E.symm x) ↔ ∃ R ∈ V i, ∃ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧
        E (cS i R) = x ∧ E (cS i R') = x' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R'
    rw [hjx, hjx', hx2, hx2', Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE_mk, hle i j j']
    constructor
    · intro h3
      exact ⟨st i j, (hst _ _).1, st i j', (hst _ _).1, (hst _ _).2.1, (hst _ _).2.1, by rw [hcSst], by rw [hcSst],
        by rw [(hst _ _).2.2, (hst _ _).2.2]; exact h3⟩
    · rintro ⟨R, hR, R', hR', hvR, hvR', h3, h4, h5⟩
      rw [(hcS i R hR hvR j).1 (E.injective h3), (hcS i R' hR' hvR' j').1 (E.injective h4)]
      exact h5
  · intro i R hR R' hR' hvR hvR'
    obtain ⟨j, hj, hjs⟩ := hcS' i R hR hvR
    obtain ⟨j', hj', hjs'⟩ := hcS' i R' hR' hvR'
    have hb : E.symm (E (cS i R)) = ⟨i, j⟩ := by rw [Equiv.symm_apply_apply, hj]
    have hb' : E.symm (E (cS i R')) = ⟨i, j'⟩ := by rw [Equiv.symm_apply_apply, hj']
    let Q8 : (Σ i, Fin (n i)) → (Σ i, Fin (n i)) → Prop := fun b' b =>
      Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE le b' b → ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ w : Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b') → ℤ,
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b m (Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap gm b' b w) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass evm i b' m w
    have hQ : Q8 ⟨i, j'⟩ ⟨i, j⟩ := by
      intro hl m hm w
      rw [Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE_mk] at hl
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass_mk, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaClass_mk, Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap_mk]
      exact hcomp i j j' hl m (hjs ▸ hm) w
    show Q8 (E.symm (E (cS i R'))) (E.symm (E (cS i R)))
    rw [hb, hb']; exact hQ

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
