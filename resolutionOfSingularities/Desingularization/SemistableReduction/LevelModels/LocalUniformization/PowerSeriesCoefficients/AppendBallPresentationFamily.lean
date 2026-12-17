import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSmoothBallLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsAppendBallPresentationFamily_of_cubeProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hK : CoeffPreservationProperties vk)
    (hA : CoeffSpanProperties vk) (hT : TorusPresentationProperties vk) (hCh : ChainProperties vk) (hCB : MoveCommutesWithBall vk) (hSm : LogSubmersiveOfUnitLogJacobian vk) (hBallPresentationProperties : BallPresentationProperties vk)
    (hTC : CubeTorusCompat vk) (hBK : BallPreservesPoints vk) (hBFam : ExistsBallFamily vk) (hCF : CubeTowers.CubeProperties vk) : CubeTowers.ExistsAppendBallFamily vk := by
  intro A B i T N s V C c J' hS hcond hgood
  have hkeepAll := hBK A B i T N s V C c J' hS hcond
  obtain ⟨m, hmT, hmlev, hm⟩ := hBFam A B i T N s V C c J' hS hkeepAll
  classical
  obtain ⟨K₀, hK₀, htor, hfam, hcompat, hcT, hcc⟩ := c.lev
  obtain ⟨K₀', hK₀', hTK', hmK', hmcomp'⟩ := hmlev
  obtain ⟨Cs, hCs, hL0lev⟩ := exists_adjoin_constants_eq_and_isFieldOfDefinition hK₀ hK₀'
  have hcoord : ∀ l, ∃ S : Finset B.K, (∃ z ∈ C.X, ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) ∧
      m.p l ∈ m.presentationsAt z) → ∃ (xs : Fin (m.p l).N → B.K) (εs : Fin (m.p l).N → Bool), (∀ a, xs a ∈ S) ∧
      IsTranslationBy (m.p l).τ xs εs X T ∧ ∀ a, εs a = true → xs a ≠ 0 := by
    intro l
    by_cases h : ∃ z ∈ C.X, ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) ∧ m.p l ∈ m.presentationsAt z
    · obtain ⟨z, hz, y, hy, hzy, hpl⟩ := h
      obtain ⟨σ, _, x, ε, τ₀, e, hLs, hball⟩ := (hm z hz _ hpl).2 y hy hzy
      refine ⟨Finset.univ.image (fun a => i (x (e a))), fun _ => ⟨_, _, fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a),
        hball.2, fun a ha => ?_⟩⟩
      have hmem := hLs.mem (e a)
      rw [if_pos ha] at hmem
      obtain ⟨m₁, hm₁, m₂, hm₂, he⟩ := hmem
      rw [he]; exact (map_ne_zero i).2 (div_ne_zero hm₁.2.1 hm₂.2.1)
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Sx hSx using hcoord
  haveI : Fintype m.ι := @Fintype.ofFinite _ m.fin
  obtain ⟨C₂, hLlev, hH⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hL0lev (Finset.univ.biUnion Sx ∪ {T})
  have hCs' : ∀ x ∈ K₀', x ∈ Subfield.closure ((K₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) := fun x hx => by
    rw [hCs]; exact Subfield.subset_closure (Or.inl hx)
  set L0 := Subfield.closure ((K₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) with hL0def
  set L := Subfield.closure ((L0 : Set B.K) ∪ algebraMap k B.K '' (C₂ : Set k)) with hLdef
  have hL0L : L0 ≤ L := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hK₀L : K₀ ≤ L := fun x hx => hL0L (Subfield.subset_closure (Or.inl hx))
  have hK₀'L : K₀' ≤ L := fun x hx => hL0L (hCs' x hx)
  have hTL : T ∈ L := hH T (Finset.mem_union_right _ (Finset.mem_singleton_self T))
  have hSL : ∀ l, ∀ x ∈ Sx l, x ∈ L := fun l x hx =>
    hH x (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hx⟩))
  have hkeepL : ∀ p : LocalPresentation vk B.K, (∀ f ∈ K₀, ∀ d, coeff d (p.τ f) ∈ K₀) → ∀ f ∈ L, ∀ d, coeff d (p.τ f) ∈ L :=
    fun p hp => coeff_mem_adjoin_constants_of_coeff_mem p.τ p.id0 (coeff_mem_adjoin_constants_of_coeff_mem p.τ p.id0 hp _) _
  have hkeepL' : ∀ p : LocalPresentation vk B.K, (∀ f ∈ K₀', ∀ d, coeff d (p.τ f) ∈ K₀') → ∀ f ∈ L, ∀ d, coeff d (p.τ f) ∈ L := by
    intro p hp
    have h0 : ∀ f ∈ Subfield.closure ((K₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)), ∀ d,
        coeff d (p.τ f) ∈ Subfield.closure ((K₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) := by
      rw [show Subfield.closure ((K₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) =
        Subfield.closure ((K₀' : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) from hCs]
      exact coeff_mem_adjoin_constants_of_coeff_mem p.τ p.id0 hp _
    exact coeff_mem_adjoin_constants_of_coeff_mem p.τ p.id0 h0 _
  have hmL : ∀ z, ∀ q ∈ m.presentationsAt z, ∀ f ∈ L, ∀ d, coeff d (q.τ f) ∈ L := by
    rintro z q ⟨l, rfl, -⟩; exact hkeepL' _ (hmK' l)
  have hlevComm : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ q ∈ m.presentationsAt z,
      ∀ (τ : LocalPresentation vk B.K), (∀ f ∈ L, ∀ d, coeff d (τ.τ f) ∈ L) → T ≠ 0 → CommutesUpToSubstitution z τ.τ q.τ → CommutesUpToSubstitutionOver L z τ.τ q.τ := by
    intro z hz y hy hzy q hq τ hτL hT0 hcs
    obtain ⟨g, hg1, hg2, hg3⟩ := hcs
    have hq2 := hq
    obtain ⟨l, hql, -⟩ := hq2
    subst hql
    obtain ⟨xs, εs, hxsS, htrs, hx0s⟩ := hSx l ⟨z, hz, y, hy, hzy, hq⟩
    exact ⟨g, fun j => ⟨coeff_mem_subfield_of_isTranslationBy vk τ.τ (m.p l).τ xs εs T τ.id0 htrs hT0 hx0s L hτL (hmL z _ hq)
      (fun a => hSL l _ (hxsS a)) hTL g hg2 hg3 j, hg1 j⟩, hg2, hg3⟩
  have hvars : IsPureTranscendentalGeneratedBy i ![T] := isPureTranscendentalGeneratedBy_of_algebraicIndependent i T hS.cube.indep hS.cube.gen
  have hkq : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, MapsCoeffsInto q.τ z := fun z hz q hq =>
    mapsCoeffsInto_of_isBallPresentationAt hA (hm z hz q hq).1 (fun y hy hd p hp => hkeepAll z hz y hy hd p hp)
  have hπst : m.StabilizesIdeal C.X (pullback C.X C.π) := by
    intro z hz p hp f hf
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz p hp).2 y hy hzy
    obtain ⟨g0, hg0M, -, hC, hTz, -, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    obtain ⟨u, hu, -, hpu⟩ := scalesByUnit_of_isBallTranslation hBallPresentationProperties i A.boundaryIdeal T y z hzy.1 hTz hL p e hball (hL.scales g0 hg0M)
    rw [hC] at hf ⊢
    have := hK.kspan p.τ (hkq z hz p hp) (S := {i g0}) (T := {i g0})
      (by rintro f rfl; intro d; rw [hpu, coeff_C_mul]; exact mem_span_singleton_iff.2 ⟨_, hu d, mul_comm _ _⟩) f hf
    have h := hIc.span (R := z) (I := {i g0})
    refine hasCoeffsIn_mono ?_ this
    rw [h.2.1]; exact h.2.2.1
  have hrad : ∀ l, ∀ R ∈ spec (m.A l), (m.p l).T ∈ monomials (pullback C.X C.π) R := by
    intro l z hzA
    have hz : z ∈ C.X := (m.chart l).2.1 hzA
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, hg0M, -, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    rw [hmT l]
    exact mem_monomials_of_pow_mem_span hC (hzy.1 (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)) hTz hT0 n hn
  have hcommTS : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, CommutesUpToSubstitutionOver L z c.tor.τ q.τ := by
    intro z hz q hq
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, -, -, -, -, hT0', -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    refine hlevComm z hz y hy hzy q hq c.tor (hkeepL _ htor) hT0' ?_
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact commutesUpToSubstitution_of_isAdmissibleMove hA hCB hBallPresentationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball c.tor.τ c.tor.id0
      (isAdmissibleMove_torusPresentation hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy)
  have hcommT : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, CommuteUpToSubstitution z c.tor q := fun z hz q hq => commuteUpToSubstitution_of_commutesUpToSubstitutionOver hLlev (hcommTS z hz q hq)
  have hcommS : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, CommutesUpToSubstitutionOver L z p.τ q.τ := by
    intro m' hm' z hz p hp q hq
    have hpL : ∀ f ∈ L, ∀ d, coeff d (p.τ f) ∈ L := by
      obtain ⟨i₀, hpi, -⟩ := hp; rw [hpi]; exact hkeepL _ (hfam m' hm' i₀).2
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨g0, -, -, -, -, hT0', -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    refine hlevComm z hz y hy hzy q hq p hpL hT0' ?_
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    obtain ⟨g0, -, -, -, hTz, hT0, -, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
    exact commutesUpToSubstitution_of_isAdmissibleMove hA hCB hBallPresentationProperties i A.boundaryIdeal T y z hzy.1 hTz hT0 hvars hL q e hball p.τ p.id0
      (isAdmissibleMove_of_mem_presentationsAt hB hV hI hN hCF hK hIc hCh hS hz hy hzy hm' hp)
  have hcomm : ∀ m' ∈ c.M, ∀ z ∈ C.X, ∀ p ∈ m'.presentationsAt z, ∀ q ∈ m.presentationsAt z, CommuteUpToSubstitution z p q :=
    fun m' hm' z hz p hp q hq => commuteUpToSubstitution_of_commutesUpToSubstitutionOver hLlev (hcommS m' hm' z hz p hp q hq)
  have hunit : ∀ z ∈ C.X, ∀ q ∈ m.presentationsAt z, IsUnitIn z q.T → LogSubmersive (pullback C.X C.π) z (expansionOfList [c.tor, q]) := by
    intro z hz q hq hu
    obtain ⟨y, hy, hzy⟩ := hS.ov z hz
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hball⟩ := (hm z hz q hq).2 y hy hzy
    have hlevw : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList [c.tor, q]).τ := ⟨L, hLlev, GaussNorms.coeff_expansionOfList_mem_subfield L [c.tor, q] fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hkeepL _ htor
      · exact hmL z _ hq⟩
    exact logSmooth_pullback_expansionOfList_of_isBallLocalization hB hV hI hN hCF hK hA hT hCh hTC hBallPresentationProperties hSm hS hgood hz hy hzy hL q e hball (hkq z hz q hq) hu hlevw
  refine ⟨⟨c.tor, c.isTor, c.M ++ [m], ?_, ?_, ?_, ?_, ?_, ?_⟩, m, rfl, fun z hz p hp => (hm z hz p hp).1⟩
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.πst m' h
    · rw [List.mem_singleton] at h; subst h; exact hπst
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.rad m' h
    · rw [List.mem_singleton] at h; subst h; exact hrad
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.commT m' h
    · rw [List.mem_singleton] at h; subst h; exact hcommT
  · rw [List.pairwise_append]
    refine ⟨c.comm, List.pairwise_singleton _ _, ?_⟩
    intro m' hm' m'' hm''
    rw [List.mem_singleton] at hm''
    subst hm''
    exact hcomm m' hm'
  · intro m' hm'
    rcases List.mem_append.1 hm' with h | h
    · exact c.unit m' h
    · rw [List.mem_singleton] at h; subst h; exact hunit
  · refine ⟨L, hLlev, hkeepL _ htor, ?_, ?_, ?_, ?_⟩
    · intro m' hm' l
      rcases List.mem_append.1 hm' with h | h
      · exact ⟨hK₀L (hfam m' h l).1, hkeepL _ (hfam m' h l).2⟩
      · rw [List.mem_singleton] at h; subst h
        exact ⟨by rw [hmT l]; exact hTL, hkeepL' _ (hmK' l)⟩
    · intro m' hm' l l' R hR
      rcases List.mem_append.1 hm' with h | h
      · obtain ⟨cc, h1, h2, h3⟩ := hcompat m' h l l' R hR
        exact ⟨cc, h1, fun a d => hK₀L (h2 a d), h3⟩
      · rw [List.mem_singleton] at h; subst h
        obtain ⟨cc, h1, h2, h3⟩ := hmcomp' l l' R hR
        exact ⟨cc, h1, fun a d => hK₀'L (h2 a d), h3⟩
    · intro m' hm' z hz q hq
      rcases List.mem_append.1 hm' with h | h
      · exact commuteUpToSubstitutionOverSubfield_mono hK₀L (hcT m' h z hz q hq)
      · rw [List.mem_singleton] at h; subst h
        exact hcommTS z hz q hq
    · rw [List.pairwise_append]
      refine ⟨hcc.imp fun h z hz p hp q hq => commuteUpToSubstitutionOverSubfield_mono hK₀L (h z hz p hp q hq), List.pairwise_singleton _ _, ?_⟩
      intro m' hm' m'' hm''
      rw [List.mem_singleton] at hm''; subst hm''
      exact hcommS m' hm'
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
