import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive
universe u

theorem cubeLogJacobianUnit_of_monomialsMemMono (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hSubm : LogSubmersiveOfLogJacobianUnit k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k)
    (hMonomialsMemMono : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) : CubeLogSubmersiveOfLogSubmersive k := by
  classical
  intro K K' _ _ _ _ i ι _ v N j j' Gr Gr' σ R R' π π' g tor q tor' q' hQ hpc hT hT' hInd hR hgR hg0 hπ
    hR'sp hdom hπ' hgood hKt hKq hrad hLS
  obtain ⟨c, a, hdet⟩ := hLS
  obtain ⟨h, -⟩ := hT.2.2
  obtain ⟨h', -⟩ := hT'.2.2
  obtain ⟨hq, -⟩ := hInd.1
  obtain ⟨τ', hτ', hmv'⟩ := hA.word_hom [tor', q']
  have hle : R.map i ≤ R' := hdom.1
  have hgR' : i g ∈ R' := hle ⟨g, hgR, rfl⟩
  have hsub' : π' R' ⊆ R' := by
    rw [hπ']; exact spanIn_subset R' (by simpa using hgR')
  have hsub : π R ⊆ R := by
    rw [hπ]; exact spanIn_subset R (by simpa using hgR)
  have hig0 : i g ≠ 0 := fun h0 => hg0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  have hnz : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact Submodule.subset_span rfl, hig0⟩
  have hCR' : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR'sp).2.1
  have hvR : ∀ b, v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))))
  have hwR : ∀ b, i g ^ N b / v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hQ.2.1.ne_zero b
  have hvM : ∀ b, v b ∈ monomials π' R' := fun b =>
    mem_monomials_of_pow_mem_spanIn hπ' hgR' (hvR b) (hv0 b) (N b)
      (mem_spanIn_singleton.mpr ⟨_, hwR b, (div_mul_cancel₀ _ (hv0 b)).symm⟩)
  have h1M : (1 : K') ∈ monomials π' R' :=
    mem_monomials_of_pow_mem_spanIn hπ' hgR' R'.one_mem one_ne_zero 1 (mem_spanIn_singleton.mpr ⟨i g, hgR', by ring⟩)
  have heM : ∀ l, ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', i (c.e l : K) = m / m' := by
    intro l
    obtain ⟨b, hb, b', hb', hbb⟩ := exists_sub_of_mem_closure c.Q (Pi.single l 1) (by rw [c.gen]; trivial)
    have hm := (hMonomialsMemMono K π R hR hsub c b hb).1
    have hm' := (hMonomialsMemMono K π R hR hsub c b' hb').1
    refine ⟨_, map_mem_monomials i hπ hπ' hle hgR hm, _, map_mem_monomials i hπ hπ' hle hgR hm', ?_⟩
    rw [← map_div₀, ← laurentMonomial_sub, ← hbb, laurentMonomial_single]
  have hyR : ∀ l, c.y l ∈ R := by
    intro l
    have : c.y l ∈ nonUnitsIn R := by rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hWR : ∀ l, c.W l ∈ R := by
    intro l
    have := (Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift c.dim.1 c.res l).1
    simpa using this
  have hIsPt : IsPoint R' := isPoint_of_mem_spec_cubeChartOfGenerator hB hNF i v N hQ g hR hR'sp hdom
  have htr : HasPDegree (ringExpChar K') K' (Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι)) := by
    haveI := essFiniteType_of_isPoint hB hR
    haveI := essFiniteType_of_isPoint hB hIsPt
    have e1 : Algebra.trdeg k K' = ((Fintype.card ι : ℕ) : Cardinal.{u}) + Algebra.trdeg k K := by
      rw [trdeg_eq_add_card_of_algebraicIndependent i v hQ.2.1 hQ.2.2, add_comm]
    have h1 := ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := K') (K' := K) (n := c.r + c.c + c.d) e1).2 c.dim
    have hc : Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι) = Fintype.card ι + (c.r + c.c + c.d) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    rw [hc]; exact h1
  have hkeep : Preserves τ' R' := by
    have := hA.word_keeps [tor', q'] (S := (R' : Set K')) R'.zero_mem (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [hKt, hKq])
    intro f hf; rw [hτ']; exact this f hf
  have hradτ : ∀ f ∈ π' R', HasCoeffsIn (radicalIn R' (π' R')) (τ' f) := by
    have hkr := hK.krad tor'.τ hKt hsub' (fun f hf => (hrad f hf).1)
    have h0r : (0 : K') ∈ radicalIn R' (π' R') :=
      ⟨R'.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R' _).zero_mem⟩
    intro f hf
    rw [hτ']
    have hw := hasCoeffsIn_wordExpansion_singleton q' _ h0r f (hrad f hf).2
    have key : ∀ d' : Fin tor'.N ⊕ (wordExpansion [q']).σ →₀ ℕ,
        coeff d' (compExpansion tor'.τ (wordExpansion [q']).τ f) ∈ radicalIn R' (π' R') := by
      intro d'
      rw [coeff_compExpansion]
      exact hkr _ (hw _) _
    exact key
  let x : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → K' :=
    Sum.elim (Sum.elim (fun l => i (c.e l : K)) (Sum.elim (fun l => i (c.y l)) (fun l => i (c.W l)))) v
  let ε : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)
  let a' : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → (wordExpansion [tor', q']).σ :=
    Sum.elim (fun l => wordVarMap σ h h' hq (a l)) (fun b => torusVarOfCubeVar (M' := q'.N) σ h' b)
  have hx : ∀ r, if ε r then ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', x r = m / m' else x r ∈ R' := by
    rintro ((l | l | l) | b)
    · simpa [ε, x] using heM l
    · simpa [ε, x] using hle ⟨_, hyR l, rfl⟩
    · simpa [ε, x] using hle ⟨_, hWR l, rfl⟩
    · simp only [ε, x, Sum.elim_inr, if_true]
      exact ⟨v b, hvM b, 1, h1M, by rw [div_one]⟩
  have ha'1 : ∀ l, a' (Sum.inl l) = wordVarMap σ h h' hq (a l) := fun _ => rfl
  have ha'2 : ∀ b, a' (Sum.inr b) = torusVarOfCubeVar (M' := q'.N) σ h' b := fun _ => rfl
  have WL := coeff_wordExpansion_map_of_induces i v Gr Gr' σ hpc hT hT' hInd h h' hq
  have W1 : ∀ (u : (wordExpansion [tor, q]).σ) (f : K),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (i f)) =
        i (coeff (Finsupp.single u 1) ((wordExpansion [tor, q]).τ f)) := WL.1
  have W2 : ∀ (b : ι) (f : K),
      coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (i f)) = 0 :=
    WL.2.1
  have W3 : ∀ (b : ι) (u : (wordExpansion [tor, q]).σ),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (v b)) = 0 :=
    WL.2.2.1
  have W4 : ∀ (b b' : ι),
      coeff (Finsupp.single (torusVarOfCubeVar (M' := q'.N) σ h' b' : (wordExpansion [tor', q']).σ) 1) ((wordExpansion [tor', q']).τ (v b)) =
        if b = b' then v b else 0 := WL.2.2.2
  set M := (Matrix.of fun r l => coeff (Finsupp.single (a l) 1)
    (Sum.elim (fun r => C ((c.e r : K)⁻¹) * (wordExpansion [tor, q]).τ (c.e r))
      (Sum.elim (fun r => (wordExpansion [tor, q]).τ (c.y r)) (fun r => (wordExpansion [tor, q]).τ (c.W r))) r)) with hM
  have hmat : (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))) = Matrix.fromBlocks (M.map i) 0 0 1 := by
    ext r l
    rcases r with (r | r | r) | b <;> rcases l with l | b'
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W3 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;>
      exact (congrArg (fun z => (v b)⁻¹ * z) (W4 b b')).trans (by split_ifs <;> simp [hv0 b])
  have hdetU : IsUnitIn R' (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))).det := by
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have e : (M.map i).det = i M.det := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
    rw [e]
    exact isUnitIn_mono hle (isUnitIn_map i hdet)
  exact hSubm π' R' (wordExpansion [tor', q']) τ' x ε a' hIsPt hgood hsub' hnz hτ' hmv' hkeep hradτ htr hx hdetU

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
