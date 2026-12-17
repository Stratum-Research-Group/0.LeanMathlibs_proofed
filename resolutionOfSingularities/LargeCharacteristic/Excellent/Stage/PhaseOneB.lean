import LargeCharacteristic.Stage.PhaseOneDefs
import LargeCharacteristic.Stage.Points
import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Stage.PhaseOneEnd
import LargeCharacteristic.Stage.PhaseOneTrivialFibre
import LargeCharacteristic.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Stage.PhaseOneGeneration
import LargeCharacteristic.Stage.PhaseOneSuccessorParity
import LargeCharacteristic.Stage.PhaseOneSuccessorSep
import LargeCharacteristic.Stage.PhaseOneSuccessorVertex
import LargeCharacteristic.Stage.PhaseOneB
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.Points
import LargeCharacteristic.Excellent.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist
import LargeCharacteristic.Excellent.Stage.PhaseOneEnd
import LargeCharacteristic.Excellent.Stage.PhaseOneTrivialFibre
import LargeCharacteristic.Excellent.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Excellent.Stage.PhaseOneGeneration
import LargeCharacteristic.Excellent.Stage.PhaseOneGenData
import LargeCharacteristic.Excellent.Stage.PhaseOneGenBasis
import LargeCharacteristic.Excellent.Stage.PhaseOneSuccessorParity
import LargeCharacteristic.Excellent.Stage.PhaseOneParity
import LargeCharacteristic.Excellent.Stage.PhaseOneLevels
import LargeCharacteristic.Excellent.Stage.PhaseOneSuccessorSep
import LargeCharacteristic.Excellent.Stage.PhaseOneSuccessorVertex
import LargeCharacteristic.Excellent.Stage.LiftWeights

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

structure PhaseOneSetting (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) : Prop where
  noetherian : IsNoetherianRing R
  excellent : IsExcellentRing R
  s1 : st.S1
  s2 : st.S2
  s3 : st.S3
  s5 : st.S5
  eft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q)
  dim_le : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
    ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞)
  le_io : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt (st := st) I q hq
  one_lt_mu : 1 < ioMu io₀

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem phaseOne_minimalPrimes_sigma (h : PhaseOneSetting I st io₀) :
    (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes ⊆ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ∧
      ∀ q : Ideal st.algebra, q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ↔
        (q.IsPrime ∧ st.IsPoint q ∧ AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀ ≤ q) := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io

theorem phaseOne_centre_comap_minimalPrime (h : PhaseOneSetting I st io₀) (q : Ideal st.algebra)
    [q.IsPrime] (hq : q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀) :
    let Pq := (I.centre (Localization.AtPrime q)).comap
      (algebraMap st.algebra (Localization.AtPrime q))
    Pq ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ∧ Pq ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes ∧
      ∀ n ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes, n ≤ q → n = Pq := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSigma_centre_comap_minimalPrime I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io q hq

theorem phaseOne_isHomogeneous_centreIdeal (h : PhaseOneSetting I st io₀) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) : IsHomogeneousIdealOf (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a) := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSigma_isHomogeneous_centreIdeal I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io ha ha'

theorem phaseOne_map_centreIdeal (h : PhaseOneSetting I st io₀) (q : Ideal st.algebra) [q.IsPrime]
    (hq : st.IsPoint q) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
      (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
        I.ideal (Localization.AtPrime q) a) ∧
    (q ∉ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
      (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
        ⊤) := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSigma_map_centreIdeal I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io q hq ha ha'

theorem phaseOne_centreIdeal_not_le (h : PhaseOneSetting I st io₀) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ x ∈ Z, ¬ (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).comap (algebraMap R st.algebra) ≤ x := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact trivialFibre_centreIdeal_not_le I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io h.one_lt_mu Z hS4 hZ
    hreg ha ha'

theorem phaseOne_tau_mem_centreIdeal (h : PhaseOneSetting I st io₀)
    (hne : (AffineStage.phaseOneSigma (st := st) I io₀ ep₀).Nonempty) (j : Fin r) (hj : 0 < ep₀ j) :
    st.tauElem j ∈ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (ep₀ j) := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSigma_tau_mem_centreIdeal I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io j hj

theorem phaseOne_generation (h : PhaseOneSetting I st io₀) (q : Ideal st.algebra) [q.IsPrime]
    (hq : q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
        (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
          ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
        0 ≤ α i ∧ α i ≤ 1 ∧
        (α i = 0 → z i ∈ q) ∧ (0 < α i → z i ∈ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (α i))) ∧
      Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q}) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
          (IsLocalRing.CotangentSpace (Localization.AtPrime q)) =
        e + {j | st.tauElem j ∈ q}.ncard ∧
      ∀ a : ℝ,
        (generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) a).map
            (algebraMap st.algebra (Localization.AtPrime q)) =
          Ideal.span {g | ∃ (β : Fin e →₀ ℕ) (γ : Fin r →₀ ℕ),
            (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
            a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
            g = algebraMap st.algebra (Localization.AtPrime q)
              ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)} := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneGeneration_of_data I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io q hq

structure PhaseOneStepData (N : ℕ) (e : Fin r → ℕ) : Prop where
  even_N : Even N
  pos_N : 0 < N
  e_eq : ∀ j, (e j : ℝ) = N * ep₀ j
  even_e : ∀ j, Even (e j)
  const : ∀ q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
    0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
      haveI := hq
      I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N)

def phaseOneFiltration (N : ℕ) (i : ℤ) : Ideal st.algebra :=
  generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N)

theorem phaseOne_filtration_generated (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) :
    (∀ i, IsHomogeneousIdealOf (phaseOneFiltration I st io₀ ep₀ N i)) ∧
    (∀ i : ℤ, i ≤ 0 → phaseOneFiltration I st io₀ ep₀ N i = ⊤) ∧
    ∃ (n : ℕ) (g : Fin n → st.algebra) (lev : Fin n → ℕ),
      (∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous ∧ 1 ≤ lev t ∧ lev t ≤ N) ∧
      ∀ i : ℤ, phaseOneFiltration I st io₀ ep₀ N i =
        Ideal.span {x | ∃ β : Fin n →₀ ℕ, i ≤ ∑ t, (β t : ℤ) * lev t ∧ x = ∏ t, g t ^ β t} := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact filtrationGen_phaseOne I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io hD.even_N hD.pos_N hD.const

theorem phaseOne_successor_S5 (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st (phaseOneFiltration I st io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st') : st'.S5 := by
  exact phaseOne_successor_S5_of I st io₀ ep₀ h.s5 h.noetherian h.s1 hD.even_N hD.pos_N hD.e_eq
    hD.even_e hD.const (phaseOne_filtration_generated I st io₀ ep₀ h hD).1
    (fun q _ hq => phaseOne_centre_comap_minimalPrime I st io₀ ep₀ h q hq)
    (fun q _ hq => phaseOne_generation I st io₀ ep₀ h q hq)
    (fun q _ hq _ ha ha' => phaseOne_map_centreIdeal I st io₀ ep₀ h q hq ha ha') st' hst' hgood

theorem phaseOne_successor_io_lt (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st (phaseOneFiltration I st io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] (hpt : st'.IsPoint q')
    (hE : ExcLocal k d (Localization.AtPrime q')) (hT : st'.tauElem (Fin.last r) ∈ q') :
    io₀ < AffineStage.ioAt (st := st') I q' hq' := by
  have := h.noetherian
  have : Fact (IsExcellentRing R) := ⟨h.excellent⟩
  exact phaseOneSuccessorVertex_io_lt I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io hD.even_N hD.pos_N hD.const st'
    hst' h.one_lt_mu h.dim_le hgood q' hpt hE hT

theorem phaseOne_successor_of_T_notMem (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st (phaseOneFiltration I st io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] (hpt : st'.IsPoint q')
    (hT : st'.tauElem (Fin.last r) ∉ q') :
    ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ q ∉ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ∧
      AffineStage.ioAt (st := st') I q' hq' = AffineStage.ioAt (st := st) I q hq ∧ AffineStage.epAt (st := st') I q' hq' = Fin.snoc (AffineStage.epAt (st := st) I q hq) 0 := by
  exact phaseOne_successor_of_T_notMem_of I st io₀ ep₀ h.noetherian h.s1 h.eft h.dim_le hD.pos_N
    (phaseOne_filtration_generated I st io₀ ep₀ h hD).1
    (fun q _ hq _ ha ha' => phaseOne_map_centreIdeal I st io₀ ep₀ h q hq ha ha') st' hst' hgood q'
    hpt hT

theorem phaseOne_S6_of_mu_eq_one [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (hEFT : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ExcLocal k d (Localization.AtPrime q))
    (hmu : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      I.mu (Localization.AtPrime q) = 1) : st.S6 := by
  exact phaseOneEnd_S6 I st hS1 hS5 hEFT hmu

end LargeCharacteristic.Excellent

end
