import Foliation.Curves.Local.NormalModule.GaloisInvariantConnectionMatrix
import Foliation.Algebra.CyclicVector

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (K) in

def khatSubfield : Subfield Ω := K.toSubfield.topologicalClosure

theorem mem_khatSubfield {x : Ω} : x ∈ khatSubfield K ↔ x ∈ completionIn K := Iff.rfl

variable (S : DenseBlockData F)

theorem normalConnection_sum_smul_relativeDifferentialDense (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) (hstd : S.IsStandard)
    (hD : S.IsDerivationBounded) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (c : Fin S.trdeg → Ω) :
    S.normalConnection hext (∑ l, c l • S.relativeDifferentialDense l) = ∑ q, (S.extendedDerivation (c q) + ∑ l, c l * S.connectionEntry l q) • S.relativeDifferentialDense q := by
  obtain ⟨-, nab, hnab, hcon⟩ := S.normalConnection_isConnection hC15 hB hstd hD hext
  have hL10 := S.normalConnection_relativeDifferentialDense_eq_sum_B hC15 hB hC10 hstd hD hext
  rw [← hnab, map_sum]
  have hc1 : ∀ x, nab (c x • S.relativeDifferentialDense x) = S.extendedDerivation (c x) • S.relativeDifferentialDense x + c x • nab (S.relativeDifferentialDense x) := fun x => hcon _ _
  simp only [hc1, hnab, hL10, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib,
    Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]

theorem relativeDifferentialDense_eq_dualBasis (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) :
    S.relativeDifferentialDense = (dzBasis S hstd hB hdz).dualBasis := by
  funext l
  apply (dzBasis S hstd hB hdz).ext
  intro q
  rw [Module.Basis.dualBasis_apply_self]
  show differentialOf K (S.denseBlock l) ((dzBasis S hstd hB hdz q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = _
  rw [dzBasis_apply, show S.denseBlock l = ((zKa S hstd l : algClosureInCompletion K) : Ω) from rfl, evalAt_apply, partialDenseDerivation_zKa S hstd hdz]
  by_cases h : l = q
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

variable {S} in

def dhatOnKhat (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K) : Derivation ℤ (khatSubfield K) (khatSubfield K) :=
  Derivation.mk'
    { toFun := fun x => ⟨S.extendedDerivation x, hmap x x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun n x => by ext; simp }
    (fun x y => by ext; simp [Derivation.leibniz, smul_eq_mul])

theorem dhatOnKhat_apply (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K) (x : khatSubfield K) :
    ((dhatOnKhat hmap x : khatSubfield K) : Ω) = S.extendedDerivation x := rfl

variable {S} in

def nablaCoord (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K) (hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K) :
    (Fin S.trdeg → khatSubfield K) →+ (Fin S.trdeg → khatSubfield K) where
  toFun c := fun q => dhatOnKhat hmap (c q) + ∑ l, c l * ⟨S.connectionEntry l q, hBm l q⟩
  map_zero' := by funext q; simp
  map_add' a b := by funext q; simp [add_mul, Finset.sum_add_distrib]; abel

theorem nablaCoord_apply (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K) (hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K)
    (c : Fin S.trdeg → khatSubfield K) (q : Fin S.trdeg) :
    ((nablaCoord hmap hBm c q : khatSubfield K) : Ω) = S.extendedDerivation (c q) + ∑ l, (c l : Ω) * S.connectionEntry l q := by
  simp [nablaCoord, dhatOnKhat_apply]

theorem nablaCoord_smul (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K) (hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K)
    (g : khatSubfield K) (c : Fin S.trdeg → khatSubfield K) :
    nablaCoord hmap hBm (g • c) = dhatOnKhat hmap g • c + g • nablaCoord hmap hBm c := by
  funext q
  apply Subtype.val_injective
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Subfield.coe_add, Subfield.coe_mul]
  rw [nablaCoord_apply, nablaCoord_apply, dhatOnKhat_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, Derivation.leibniz]
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  ring

def coordToDual : (Fin S.trdeg → khatSubfield K) →+ Module.Dual Ω S.relativeDerivations where
  toFun c := ∑ l, ((c l : khatSubfield K) : Ω) • S.relativeDifferentialDense l
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

theorem coordToDual_apply (c : Fin S.trdeg → khatSubfield K) : coordToDual S c = ∑ l, ((c l : khatSubfield K) : Ω) • S.relativeDifferentialDense l := rfl

theorem coordToDual_smul (g : khatSubfield K) (c : Fin S.trdeg → khatSubfield K) : coordToDual S (g • c) = (g : Ω) • coordToDual S c := by
  simp [coordToDual_apply, Finset.smul_sum, smul_smul]

theorem normalConnection_coordToDual (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) (hstd : S.IsStandard)
    (hD : S.IsDerivationBounded) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K)
    (hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K) (c : Fin S.trdeg → khatSubfield K) :
    S.normalConnection hext (coordToDual S c) = coordToDual S (nablaCoord hmap hBm c) := by
  rw [coordToDual_apply, normalConnection_sum_smul_relativeDifferentialDense S hC15 hB hC10 hstd hD hext, coordToDual_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [nablaCoord_apply]

theorem iterate_normalConnection_coordToDual (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) (hstd : S.IsStandard)
    (hD : S.IsDerivationBounded) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K)
    (hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K) (c : Fin S.trdeg → khatSubfield K) (i : ℕ) :
    (S.normalConnection hext)^[i] (coordToDual S c) = coordToDual S ((nablaCoord hmap hBm)^[i] c) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm,
      Function.iterate_succ_apply']

theorem newtonSlopeOfCoeffs_eq_top_or_mem_divisibleValueGroup (hD1 : ValueGroupAndRankBounds K F) {n : ℕ} (α : Fin n → Ω) :
    newtonSlopeOfCoeffs α = ⊤ ∨ ∃ s ∈ divisibleValueGroup K, newtonSlopeOfCoeffs α = (s : EReal) := by
  unfold newtonSlopeOfCoeffs newtonSlope
  rcases isEmpty_or_nonempty (Fin n) with hI | hI
  · left; exact iInf_of_empty _
  obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := fun q : Fin n => addVal (α q) / (((n : ℝ) - q : ℝ) : EReal))
  rw [← hq]
  by_cases h0 : α q = 0
  · left
    simp only [h0]
    rw [show addVal (0 : Ω) = ⊤ from nu_zero']
    exact EReal.top_div_of_pos_ne_top (natCast_sub_fin_pos_ereal q) (EReal.coe_ne_top _)
  · right
    refine ⟨addValReal (α q) / ((n : ℝ) - q), ?_, ?_⟩
    · have hv := hD1.1 (α q) h0
      have : addValReal (α q) / ((n : ℝ) - q) = (((n : ℚ) - q)⁻¹ : ℚ) • addValReal (α q) := by
        rw [Rat.smul_def]; push_cast; ring
      rw [this]; exact Submodule.smul_mem _ _ hv
    · rw [nu_eq_neg_log_norm h0, EReal.coe_div]; rfl

end

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem exists_cyclic_vector_companion (hC2 : HenselisationFixedFieldAveraging K) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (hD1 : ValueGroupAndRankBounds K F) : S.CyclicVectorCompanionData := by
  intro hstd hD hext
  have := charZero_of_std hstd.standard
  have hdz := S.partialDenseExists_of_isStandard hstd hB
  have hmap : ∀ x ∈ completionIn K, S.extendedDerivation x ∈ completionIn K := (S.extendedDerivation_extends_and_preserves_completionIn_and_comm_decompositionGroup hC15 hB hstd hD).2.1
  have hBm : ∀ l q, S.connectionEntry l q ∈ completionIn K := (S.fixedByDecompositionGroup_eq_completionIn_and_B_mem_completionIn hC2 hC15 hB hC10 hstd hD).2
  have hne : ∃ h ∈ completionIn K, S.extendedDerivation h ≠ 0 := by
    obtain ⟨a, haK, hDa⟩ := hstd.exists_derivation_ne_zero
    refine ⟨a, subset_closure haK, ?_⟩
    rw [show S.extendedDerivation (a : Ω) = ((S.derivation a : algClosureInCompletion K) : Ω) from hext a]
    exact fun h => hDa (Subtype.val_injective h)
  obtain ⟨-, nab, hnab, hcon⟩ := S.normalConnection_isConnection hC15 hB hstd hD hext
  have hnabf : ⇑nab = S.normalConnection hext := funext hnab
  refine ⟨hmap, hne, ?_, ?_, ?_⟩
  · rw [relativeDifferentialDense_eq_dualBasis S hstd hB hdz]
    exact ⟨(dzBasis S hstd hB hdz).dualBasis.linearIndependent, (dzBasis S hstd hB hdz).dualBasis.span_eq⟩
  · intro c hc
    refine ⟨fun q => S.extendedDerivation (c q) + ∑ l, c l * S.connectionEntry l q, fun q => ?_,
      normalConnection_sum_smul_relativeDifferentialDense S hC15 hB hC10 hstd hD hext c⟩
    refine (khatSubfield K).add_mem (hmap _ (hc q)) ((khatSubfield K).sum_mem fun l _ => ?_)
    exact (khatSubfield K).mul_mem (hc l) (hBm l q)

  set V := Fin S.trdeg → khatSubfield K
  have hδ : dhatOnKhat hmap ≠ 0 := by
    obtain ⟨h, hh, hh0⟩ := hne
    intro h0
    have := congrArg (fun d : Derivation ℤ (khatSubfield K) (khatSubfield K) => ((d ⟨h, hh⟩ : khatSubfield K) : Ω)) h0
    simp only [dhatOnKhat_apply, Derivation.zero_apply, ZeroMemClass.coe_zero] at this
    exact hh0 this
  obtain ⟨m, b', hb'⟩ := Algebra.cyclicVectorExists (khatSubfield K) V (dhatOnKhat hmap) (nablaCoord hmap hBm) hδ
    (nablaCoord_smul S hmap hBm)
  have hn : Module.finrank (khatSubfield K) V = S.trdeg := Module.finrank_fin_fun _
  let bb := b'.reindex (finCongr hn)
  have hbb : ∀ j : Fin S.trdeg, bb j = (⇑(nablaCoord hmap hBm))^[(j : ℕ)] m := by
    intro j
    rw [Module.Basis.reindex_apply, hb']
    rfl
  obtain ⟨α', hα'⟩ := exists_companion_coeffs_of_cyclic_basis (nablaCoord hmap hBm) m bb hbb
  let M : Matrix (Fin S.trdeg) (Fin S.trdeg) (khatSubfield K) := Matrix.of fun i l => bb i l
  have hMu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp bb.linearIndependent
  have hMdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hMu).ne_zero
  set f := (khatSubfield K).subtype
  let T : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω := f.mapMatrix M
  have hTdet : T.det = f M.det := (RingHom.map_det f M).symm
  have hTdet0 : T.det ≠ 0 := by rw [hTdet]; exact fun h => hMdet (Subtype.val_injective h)
  set ω := coordToDual S m
  refine ⟨ω, T, fun q => (α' q : Ω), fun i l => (M i l).2, isUnit_iff_ne_zero.mpr hTdet0, ?_, ?_,
    fun q => (α' q).2, ?_, ?_, newtonSlopeOfCoeffs_eq_top_or_mem_divisibleValueGroup hD1 _⟩
  · intro i l
    rw [Matrix.inv_def, hTdet, ← RingHom.map_adjugate, Ring.inverse_eq_inv']
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← map_inv₀ f, ← map_mul]
    exact ((M.det)⁻¹ * M.adjugate i l).2
  · intro i
    rw [iterate_normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm, coordToDual_apply, ← hbb i]
    rfl
  · rw [iterate_normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm, hα', map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [coordToDual_smul, iterate_normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm]
  · intro i
    have hlast : (⇑nab)^[S.trdeg] ω = -∑ q : Fin S.trdeg, (α' q : Ω) • (⇑nab)^[q] ω := by
      rw [hnabf, iterate_normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm, hα', map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coordToDual_smul, iterate_normalConnection_coordToDual S hC15 hB hC10 hstd hD hext hmap hBm]
    have := nabla_iterate_eq_matAct_companion nab ω (fun q => (α' q : Ω)) hlast i
    rw [hnabf] at this
    exact this

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
