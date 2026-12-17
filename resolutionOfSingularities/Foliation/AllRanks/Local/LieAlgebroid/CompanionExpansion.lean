import Foliation.AllRanks.Local.LieAlgebroid.ChartPropertyTransport
import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockReduction
import Foliation.AllRanks.Local.RuleLists.ListExistence
import Foliation.AllRanks.Local.RuleLists.ExpansionFormulaBasics

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts
open GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

def MemSqAddBoundaryIdeal (S : StrictHenselianSetting k Ω E) (z : E) : Prop :=
  ∃ (c : Fin S.dim → Fin S.dim → E) (b : Fin S.dim → E), (∀ a a', c a a' ∈ S.strictHenselization) ∧ (∀ i, b i ∈ S.strictHenselization) ∧
    z = (∑ a, ∑ a', c a a' * S.regularParams a * S.regularParams a') + ∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i else 0

theorem memSqAddBoundaryIdeal_of_inSqAddBoundaryIdeal (hS : S.IsStandardRings) {z : E} (h : InSqAddBoundaryIdeal S S.regularParams z) : MemSqAddBoundaryIdeal S z := by
  obtain ⟨c, b, hc, hb, rfl⟩ := h
  exact ⟨c, b, fun a a' => hS.kummerNormalization_le (hc a a'), fun i => hS.kummerNormalization_le (hb i), rfl⟩

theorem memSqAddBoundaryIdeal_add {z w : E} (hz : MemSqAddBoundaryIdeal S z) (hw : MemSqAddBoundaryIdeal S w) : MemSqAddBoundaryIdeal S (z + w) := by
  obtain ⟨c, b, hc, hb, rfl⟩ := hz
  obtain ⟨c', b', hc', hb', rfl⟩ := hw
  refine ⟨c + c', b + b', fun a a' => S.strictHenselization.add_mem (hc a a') (hc' a a'), fun i => S.strictHenselization.add_mem (hb i) (hb' i), ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [show (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i + b' i * S.regularParams i else 0) =
      (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i else 0) +
        ∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b' i * S.regularParams i else 0 by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp]
  ring

theorem memSqAddBoundaryIdeal_neg {z : E} (hz : MemSqAddBoundaryIdeal S z) : MemSqAddBoundaryIdeal S (-z) := by
  obtain ⟨c, b, hc, hb, rfl⟩ := hz
  refine ⟨-c, -b, fun a a' => S.strictHenselization.neg_mem (hc a a'), fun i => S.strictHenselization.neg_mem (hb i), ?_⟩
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [show (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then -(b i * S.regularParams i) else 0) =
      -∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i else 0 by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp]
  ring

theorem memSqAddBoundaryIdeal_quadratic_sum (c : Fin S.dim → Fin S.dim → E) (hc : ∀ a a', c a a' ∈ S.strictHenselization) :
    MemSqAddBoundaryIdeal S (∑ a, ∑ a', c a a' * S.regularParams a * S.regularParams a') :=
  ⟨c, 0, hc, fun _ => S.strictHenselization.zero_mem, by simp⟩

theorem exists_split_of_memSqAddBoundaryIdeal {z : E} (hn : ∀ i, S.regularParams i ∈ S.strictHenselization) (hz : MemSqAddBoundaryIdeal S z) :
    ∃ (el : Fin S.dim → E) (ell : Fin S.dim → Fin S.dim → E), (∀ i, el i ∈ S.strictHenselization) ∧ (∀ a a', ell a a' ∈ S.strictHenselization) ∧
      z = (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * el i else 0) +
        ∑ a : Fin S.dim, ∑ a' : Fin S.dim, if S.numRoots ≤ (a : ℕ) ∧ S.numRoots ≤ (a' : ℕ) then S.regularParams a * S.regularParams a' * ell a a' else 0 := by
  classical
  obtain ⟨c, b, hc, hb, rfl⟩ := hz
  refine ⟨fun i => b i + (∑ a' : Fin S.dim, c i a' * S.regularParams a') + ∑ a : Fin S.dim, (if S.numRoots ≤ (a : ℕ) then c a i * S.regularParams a else 0), c,
    fun i => ?_, hc, ?_⟩
  · refine S.strictHenselization.add_mem (S.strictHenselization.add_mem (hb i) (sum_mem fun a' _ => S.strictHenselization.mul_mem (hc i a') (hn a'))) ?_
    refine sum_mem fun a _ => ?_
    split_ifs
    · exact S.strictHenselization.mul_mem (hc a i) (hn a)
    · exact S.strictHenselization.zero_mem
  have key : ∀ a a' : Fin S.dim, c a a' * S.regularParams a * S.regularParams a' =
      (if (a : ℕ) < S.numRoots then S.regularParams a * (c a a' * S.regularParams a') else 0) +
      (if (a' : ℕ) < S.numRoots then (if S.numRoots ≤ (a : ℕ) then S.regularParams a' * (c a a' * S.regularParams a) else 0) else 0) +
      (if S.numRoots ≤ (a : ℕ) ∧ S.numRoots ≤ (a' : ℕ) then S.regularParams a * S.regularParams a' * c a a' else 0) := by
    intro a a'
    by_cases h1 : (a : ℕ) < S.numRoots <;> by_cases h2 : (a' : ℕ) < S.numRoots
    · rw [if_pos h1, if_pos h2, if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_pos h1, if_neg h2, if_neg (by omega)]; ring
    · rw [if_neg h1, if_pos h2, if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg h2, if_pos (by omega)]; ring
  have e1 : (∑ a, ∑ a', c a a' * S.regularParams a * S.regularParams a') =
      (∑ a : Fin S.dim, if (a : ℕ) < S.numRoots then S.regularParams a * ∑ a' : Fin S.dim, c a a' * S.regularParams a' else 0) +
      (∑ a' : Fin S.dim, if (a' : ℕ) < S.numRoots then S.regularParams a' * ∑ a : Fin S.dim, (if S.numRoots ≤ (a : ℕ) then c a a' * S.regularParams a else 0) else 0) +
      ∑ a : Fin S.dim, ∑ a' : Fin S.dim, if S.numRoots ≤ (a : ℕ) ∧ S.numRoots ≤ (a' : ℕ) then S.regularParams a * S.regularParams a' * c a a' else 0 := by
    simp_rw [key, Finset.sum_add_distrib]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      split_ifs with h
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      · simp
  rw [e1]
  have e2 : (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * (b i + (∑ a' : Fin S.dim, c i a' * S.regularParams a') +
      ∑ a : Fin S.dim, (if S.numRoots ≤ (a : ℕ) then c a i * S.regularParams a else 0)) else 0) =
      (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then b i * S.regularParams i else 0) +
      (∑ a : Fin S.dim, if (a : ℕ) < S.numRoots then S.regularParams a * ∑ a' : Fin S.dim, c a a' * S.regularParams a' else 0) +
      (∑ a' : Fin S.dim, if (a' : ℕ) < S.numRoots then S.regularParams a' * ∑ a : Fin S.dim, (if S.numRoots ≤ (a : ℕ) then c a a' * S.regularParams a else 0) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [e2]
  ring

def shiftPastBoundary (S : StrictHenselianSetting k Ω E) {e' : ℕ} (he : S.dim = S.numRoots + e') (l : Fin e') : Fin S.dim := ⟨S.numRoots + l, by omega⟩

theorem sum_ge_boundary_eq_sum_shiftPastBoundary {M : Type*} [AddCommMonoid M] {e' : ℕ} (he : S.dim = S.numRoots + e') (f : Fin S.dim → M) :
    (∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then f l else 0) = ∑ l' : Fin e', f (shiftPastBoundary S he l') := by
  classical
  rw [← Finset.sum_filter]
  have hinj : Function.Injective (shiftPastBoundary S he) := fun a b h => by
    simp only [shiftPastBoundary, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have himg : Finset.univ.filter (fun l : Fin S.dim => S.numRoots ≤ (l : ℕ)) = Finset.univ.image (shiftPastBoundary S he) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨⟨l - S.numRoots, by omega⟩, Fin.ext (by simp [shiftPastBoundary]; omega)⟩
    · rintro ⟨l', -, rfl⟩; simp [shiftPastBoundary]
  rw [himg, Finset.sum_image fun a _ b _ h => hinj h]

theorem shiftPastBoundary_val {e' : ℕ} (he : S.dim = S.numRoots + e') (l : Fin e') : ((shiftPastBoundary S he l : Fin S.dim) : ℕ) = S.numRoots + l := rfl

def blockPosition (S : StrictHenselianSetting k Ω E) {e' : ℕ} (pos : Fin e' → ℕ) (l : Fin S.dim) : ℕ :=
  if h : S.numRoots ≤ (l : ℕ) ∧ (l : ℕ) - S.numRoots < e' then pos ⟨l - S.numRoots, h.2⟩ else 0

def blockIndex (S : StrictHenselianSetting k Ω E) {e' : ℕ} (blk : Fin e' → ℕ) (l : Fin S.dim) : ℕ :=
  if h : S.numRoots ≤ (l : ℕ) ∧ (l : ℕ) - S.numRoots < e' then blk ⟨l - S.numRoots, h.2⟩ else 0

theorem blockPosition_shiftPastBoundary {e' : ℕ} (he : S.dim = S.numRoots + e') (pos : Fin e' → ℕ) (l : Fin e') :
    blockPosition S pos (shiftPastBoundary S he l) = pos l := by
  unfold blockPosition; rw [dif_pos ⟨by simp [shiftPastBoundary], by simp [shiftPastBoundary]⟩]; congr 1; ext; simp [shiftPastBoundary]

theorem blockIndex_shiftPastBoundary {e' : ℕ} (he : S.dim = S.numRoots + e') (blk : Fin e' → ℕ) (l : Fin e') :
    blockIndex S blk (shiftPastBoundary S he l) = blk l := by
  unfold blockIndex; rw [dif_pos ⟨by simp [shiftPastBoundary], by simp [shiftPastBoundary]⟩]; congr 1; ext; simp [shiftPastBoundary]

theorem eq_shiftPastBoundary_of_ge {e' : ℕ} (he : S.dim = S.numRoots + e') {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) :
    l = shiftPastBoundary S he ⟨l - S.numRoots, by omega⟩ := Fin.ext (by simp [shiftPastBoundary]; omega)

theorem coordinate_shiftPastBoundary {e' : ℕ} (he : S.dim = S.numRoots + e') {nl : Fin e' → E} (hn : ∀ l : Fin e', boundaryNat S (S.numRoots + l) = nl l)
    (l : Fin e') : S.regularParams (shiftPastBoundary S he l) = nl l := by
  rw [← hn l]; unfold boundaryNat; rw [dif_pos (by omega)]; rfl

noncomputable def companionMatrixOfBlocks (S : StrictHenselianSetting k Ω E) {e' : ℕ} (pos blk : Fin e' → ℕ) (qlen : ℕ → ℕ) (α : ℕ → ℕ → Ω)
    (l l' : Fin S.dim) : E := by
  classical exact
  if S.numRoots ≤ (l : ℕ) ∧ S.numRoots ≤ (l' : ℕ) then
    (if blockPosition S pos l + 1 < qlen (blockIndex S blk l) then
      (if blockIndex S blk l' = blockIndex S blk l ∧ blockPosition S pos l' = blockPosition S pos l + 1 then 1 else 0)
    else (if blockIndex S blk l' = blockIndex S blk l then -S.residueEvalInv (α (blockIndex S blk l) (blockPosition S pos l')) else 0))
  else 0

theorem exists_hasCoefficientExpansions_companionMatrixOfBlocks {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSG : IsGradedStandard S) (hC : SameTowerData S D)
    {e' : ℕ} (nl : Fin e' → E) (he : S.dim = S.numRoots + e') (hn : ∀ l : Fin e', boundaryNat S (S.numRoots + l) = nl l)
    (X : Derivation k E E) (hX : IsLogDerivation S X) (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0)
    {bl : Fin e' → Fin D.numBoundary → ℤ} {pos blk : Fin e' → ℕ} {qlen : ℕ → ℕ} {α : ℕ → ℕ → Ω}
    (hB : IsCyclicBlockCompletion D X nl bl pos blk qlen α) :
    ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E),
      HasCoefficientExpansions S X fpc aij (companionMatrixOfBlocks S pos blk qlen α) eli elll ∧
      IsCompanionForm S (companionMatrixOfBlocks S pos blk qlen α) (blockPosition S pos) (blockIndex S blk) qlen α := by
  classical
  have hS := hSG.toIsStandardRings
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  have hKT : D.residueField = S.residueField := TerminalCase.kT_eq_of_compat hS hC
  have hnO : ∀ i, S.regularParams i ∈ S.strictHenselization := fun i => hS.kummerNormalization_le (hS.regularParams_mem i)
  have hD6 := gradedFrameDerivationsExist S hSG
  obtain ⟨fpc, aij, Bco0, eli0, elll0, hE⟩ := hD6.2.2.1 X ⟨1, S.strictHenselization.one_mem, X, hX, (one_smul _ _).symm⟩
  have hix : ∀ {l : Fin S.dim}, S.numRoots ≤ (l : ℕ) → (l : ℕ) - S.numRoots < e' := fun {l} hl => by omega

  have hBI : IsBlockIndexing S (blockPosition S pos) (blockIndex S blk) qlen := by
    refine ⟨fun l hl => ?_, fun l hl j hj => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m : Fin e', l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
      rw [blockPosition_shiftPastBoundary, blockIndex_shiftPastBoundary]; exact hB.position_lt_length _
    · obtain ⟨m, rfl⟩ : ∃ m : Fin e', l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
      rw [blockIndex_shiftPastBoundary] at hj
      obtain ⟨m2, ⟨hb2, hp2⟩, hu⟩ := hB.existsUnique_position m j hj
      refine ⟨shiftPastBoundary S he m2, ⟨by simp [shiftPastBoundary], by rw [blockIndex_shiftPastBoundary, blockIndex_shiftPastBoundary, hb2], by rw [blockPosition_shiftPastBoundary, hp2]⟩, ?_⟩
      rintro l'' ⟨hl'', hb'', hp''⟩
      obtain ⟨m3, rfl⟩ : ∃ m : Fin e', l'' = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl''⟩
      rw [blockIndex_shiftPastBoundary, blockIndex_shiftPastBoundary] at hb''
      rw [blockPosition_shiftPastBoundary] at hp''
      rw [hu _ ⟨hb'', hp''⟩]

  have hComp : IsCompanionForm S (companionMatrixOfBlocks S pos blk qlen α) (blockPosition S pos) (blockIndex S blk) qlen α :=
    ⟨hBI, fun l l' hl hl' => by unfold companionMatrixOfBlocks; rw [if_pos ⟨hl, hl'⟩]⟩

  have hα : ∀ m : Fin e', ∀ j < qlen (blk m), α (blk m) j ∈ algClosureInCompletion S.residueField := fun m j hj => by
    have := hB.αKT m j hj; rw [hKT] at this; exact le_relAlgClosure _ this
  have hFTa : ∀ l l', companionMatrixOfBlocks S pos blk qlen α l l' ∈ S.liftFieldAlgClosure := by
    intro l l'
    unfold companionMatrixOfBlocks
    split_ifs with h0 h1' h2 h3
    · exact ExpansionFormula.one_mem_liftFieldAlgClosure hS
    · exact zero_mem_coefficientField
    · obtain ⟨hl, hl'⟩ := h0
      have hmem : α (blockIndex S blk l) (blockPosition S pos l') ∈ algClosureInCompletion S.residueField := by
        obtain ⟨m, rfl⟩ : ∃ m : Fin e', l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
        obtain ⟨m', rfl⟩ : ∃ m : Fin e', l' = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl'⟩
        rw [blockIndex_shiftPastBoundary, blockIndex_shiftPastBoundary] at h3
        rw [blockPosition_shiftPastBoundary, blockIndex_shiftPastBoundary, ← h3]
        exact hα _ _ (hB.position_lt_length _)
      obtain ⟨hA, hA'⟩ := (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS h1 hmem).1
      exact ⟨S.strictHenselization.neg_mem hA, hA'.neg⟩
    · exact zero_mem_coefficientField
    · exact zero_mem_coefficientField

  have hrow : ∀ l : Fin S.dim, ∃ (el : Fin S.dim → E) (ell : Fin S.dim → Fin S.dim → E), (∀ i, el i ∈ S.strictHenselization) ∧
      (∀ a a', ell a a' ∈ S.strictHenselization) ∧ (S.numRoots ≤ (l : ℕ) → Statement.derivParam S X l = S.residueEvalInv (Statement.derivParamResidue S X l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then companionMatrixOfBlocks S pos blk qlen α l l' * S.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * el i else 0) +
        ∑ a : Fin S.dim, ∑ a' : Fin S.dim,
          if S.numRoots ≤ (a : ℕ) ∧ S.numRoots ≤ (a' : ℕ) then S.regularParams a * S.regularParams a' * ell a a' else 0) := by
    intro l
    by_cases hl : S.numRoots ≤ (l : ℕ)
    swap
    · exact ⟨0, 0, fun _ => S.strictHenselization.zero_mem, fun _ _ => S.strictHenselization.zero_mem, fun h => absurd h hl⟩
    suffices hw : ∃ w, MemSqAddBoundaryIdeal S w ∧ X (S.regularParams l) =
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then companionMatrixOfBlocks S pos blk qlen α l l' * S.regularParams l' else 0) + w by
      obtain ⟨w, hQ, hXw⟩ := hw
      obtain ⟨el, ell, hel, hell, hw'⟩ := exists_split_of_memSqAddBoundaryIdeal hnO hQ
      refine ⟨el, ell, hel, hell, fun _ => ?_⟩
      show X (S.regularParams l) = _
      rw [hT l hl, ExpansionFormula.lift_zero hS h1, zero_add, hXw, hw', add_assoc]
    obtain ⟨m, rfl⟩ : ∃ m : Fin e', l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
    rw [coordinate_shiftPastBoundary he hn m]
    have hsumB : (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then companionMatrixOfBlocks S pos blk qlen α (shiftPastBoundary S he m) l' * S.regularParams l' else 0) =
        ∑ m' : Fin e', companionMatrixOfBlocks S pos blk qlen α (shiftPastBoundary S he m) (shiftPastBoundary S he m') * nl m' := by
      rw [sum_ge_boundary_eq_sum_shiftPastBoundary he]; simp only [coordinate_shiftPastBoundary he hn]
    have hBm : ∀ m', companionMatrixOfBlocks S pos blk qlen α (shiftPastBoundary S he m) (shiftPastBoundary S he m') =
        if pos m + 1 < qlen (blk m) then (if blk m' = blk m ∧ pos m' = pos m + 1 then 1 else 0)
        else (if blk m' = blk m then -S.residueEvalInv (α (blk m) (pos m')) else 0) := by
      intro m'; unfold companionMatrixOfBlocks; rw [if_pos ⟨by simp [shiftPastBoundary], by simp [shiftPastBoundary]⟩]; simp only [blockPosition_shiftPastBoundary, blockIndex_shiftPastBoundary]
    rw [hsumB]
    simp only [hBm]
    rcases Nat.lt_or_ge (pos m + 1) (qlen (blk m)) with hq | hq
    ·
      obtain ⟨m2, ⟨hb2, hp2⟩, hu⟩ := hB.existsUnique_position m (pos m + 1) hq
      have hJ := hB.sub_next_mem m m2 hb2 hp2
      refine ⟨X (nl m) - nl m2, memSqAddBoundaryIdeal_of_inSqAddBoundaryIdeal hS (TerminalCase.inSqAddBoundaryIdeal_of_memMaxSqAddBoundary hV hS hC hJ), ?_⟩
      simp only [if_pos hq]
      rw [Finset.sum_eq_single m2]
      · rw [if_pos ⟨hb2, hp2⟩]; ring
      · intro m' _ hm'
        rw [if_neg (fun h => hm' (hu m' h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ m2) h
    ·
      have hq' : pos m + 1 = qlen (blk m) := le_antisymm (hB.position_lt_length m) hq
      simp only [if_neg (show ¬ pos m + 1 < qlen (blk m) by omega)]
      obtain ⟨β, hβO, hβ0, hβres, hJ⟩ := hB.last_eq_companion m hq'
      have hexp : ∀ m', ∃ d : Fin S.dim → E, (∀ i, d i ∈ S.strictHenselization) ∧ β m' = S.residueEvalInv (S.residueEval (β m')) + ∑ i, S.regularParams i * d i :=
        fun m' => hD6.2.1 (β m') (hS.kummerNormalization_le ((TerminalCase.mem_boundaryNormalization_iff_of_compat hV hS hC _).1 (hβO m')))
      choose d hd hβe using hexp
      have hev : ∀ m', S.residueEvalInv (S.residueEval (β m')) = if blk m' = blk m then S.residueEvalInv (α (blk m) (pos m')) else 0 := by
        intro m'
        split_ifs with h
        · rw [TerminalCase.ev_eq_of_isResidue hV hS hC (hβres m' h)]
        · rw [hβ0 m' h]; exact ExpansionFormula.lift_eval hS h1 zero_mem_coefficientField
      set Qd : E := ∑ m' : Fin e', ∑ i : Fin S.dim, S.regularParams i * d m' i * nl m' with hQddef
      have hQd : MemSqAddBoundaryIdeal S Qd := by
        set c : Fin S.dim → Fin S.dim → E := fun a b =>
          if h : S.numRoots ≤ (b : ℕ) ∧ (b : ℕ) - S.numRoots < e' then d ⟨b - S.numRoots, h.2⟩ a else 0 with hcdef
        have hc : ∀ a b, c a b ∈ S.strictHenselization := by
          intro a b; simp only [hcdef]; split_ifs
          · exact hd _ a
          · exact S.strictHenselization.zero_mem
        have e1 : Qd = ∑ a, ∑ b, c a b * S.regularParams a * S.regularParams b := by
          rw [Finset.sum_comm]
          rw [show (∑ b : Fin S.dim, ∑ a : Fin S.dim, c a b * S.regularParams a * S.regularParams b) =
              ∑ b : Fin S.dim, (if S.numRoots ≤ (b : ℕ) then ∑ a : Fin S.dim, c a b * S.regularParams a * S.regularParams b else 0) from
            Finset.sum_congr rfl fun b _ => by
              split_ifs with h
              · rfl
              · refine Finset.sum_eq_zero fun a _ => ?_
                simp only [hcdef]; rw [dif_neg (fun h' => h h'.1)]; ring]
          rw [sum_ge_boundary_eq_sum_shiftPastBoundary he]
          refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun a _ => ?_
          have : c a (shiftPastBoundary S he m') = d m' a := by
            simp only [hcdef]; rw [dif_pos ⟨by simp [shiftPastBoundary], by simp [shiftPastBoundary]⟩]
            exact congrArg (fun x => d x a) (Fin.ext (by simp [shiftPastBoundary]))
          rw [this, coordinate_shiftPastBoundary he hn]; ring
        rw [e1]; exact memSqAddBoundaryIdeal_quadratic_sum c hc
      refine ⟨-Qd + (X (nl m) + ∑ m' : Fin e', β m' * nl m'),
        memSqAddBoundaryIdeal_add (memSqAddBoundaryIdeal_neg hQd) (memSqAddBoundaryIdeal_of_inSqAddBoundaryIdeal hS (TerminalCase.inSqAddBoundaryIdeal_of_memMaxSqAddBoundary hV hS hC hJ)), ?_⟩
      have hβsum : (∑ m' : Fin e', β m' * nl m') =
          (∑ m' : Fin e', (if blk m' = blk m then S.residueEvalInv (α (blk m) (pos m')) else 0) * nl m') + Qd := by
        rw [hQddef, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [← hev m']
        conv_lhs => rw [hβe m']
        rw [add_mul, Finset.sum_mul]
      have hneg : (∑ m' : Fin e', (if blk m' = blk m then -S.residueEvalInv (α (blk m) (pos m')) else 0) * nl m') =
          -∑ m' : Fin e', (if blk m' = blk m then S.residueEvalInv (α (blk m) (pos m')) else 0) * nl m' := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        split_ifs <;> ring
      rw [hβsum, hneg]
      ring
  choose eli elll heli helll hrow' using hrow
  refine ⟨fpc, aij, eli, elll, ⟨hE.1, hE.2.1, fun l hl => hrow' l hl, hE.2.2.2.1, hE.2.2.2.2.1, heli,
    helll, hFTa⟩, hComp⟩

end Foliation.AllRanks.Local.LieAlgebroid
