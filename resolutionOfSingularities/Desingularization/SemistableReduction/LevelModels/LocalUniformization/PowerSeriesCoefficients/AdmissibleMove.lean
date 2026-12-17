import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoundaryIdealGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_mem_left_of_forall₂ {α β : Type*} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), h⟩
    · obtain ⟨a, ha, h'⟩ := exists_mem_left_of_forall₂ t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem scalesByUnit_of_mem_monomials (hK : CoeffPreservationProperties vk) {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (τ₀ : PowerSeriesHom vk K σ) (hmove : IsDeformationMap τ₀) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀) (hpt : IsPoint y) (hkeep : MapsCoeffsInto τ₀ y) {g0 : K}
    (hπ : π y = span y {g0}) (hg0 : g0 ∈ y) (hg0ne : g0 ≠ 0) (hc : HasCoeffsIn (span y {g0}) (τ₀ g0)) :
    ∀ m ∈ monomials π y, ScalesByUnit y τ₀ m := by
  have hsub : π y ⊆ y := by
    rw [hπ]; intro x hx; obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx; exact y.mul_mem hr hg0
  have hrad : span y {g0} ⊆ radical y (π y) := fun x hx =>
    ⟨hsub (by rw [hπ]; exact hx), 1, by rw [pow_one]; exact subset_span (by rw [hπ]; exact hx)⟩
  rintro m ⟨hmy, hm0, hmπ⟩
  have hg0π : g0 ∈ π y := by rw [hπ]; exact subset_span rfl
  obtain ⟨-, n, hn⟩ := hmπ hg0π
  obtain ⟨a, ha, e⟩ := mem_span_singleton_iff.1 hn
  have e' : m * a = g0 ^ n := by
    rw [mul_comm]
    first
      | exact e
      | exact e.symm
  have hsg : ScalesByUnit y τ₀ g0 := by
    refine ⟨MvPowerSeries.C g0⁻¹ * τ₀ g0, fun d => ?_, ?_, ?_⟩
    · rw [MvPowerSeries.coeff_C_mul]
      obtain ⟨r, hr, hre⟩ := mem_span_singleton_iff.1 (hc d)
      have hcd : MvPowerSeries.coeff d (τ₀ g0) = r * g0 := by
        first
          | exact hre.symm
          | exact hre
      rw [hcd, ← mul_assoc, mul_comm g0⁻¹ r, mul_assoc, inv_mul_cancel₀ hg0ne, mul_one]
      exact hr
    · rw [map_mul, MvPowerSeries.constantCoeff_C, hmove g0, inv_mul_cancel₀ hg0ne]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0ne, map_one, one_mul]
  exact hK.kmono τ₀ hmove hlev hpt hkeep hmy ha (by rw [e']; exact pow_ne_zero _ hg0ne)
    (by rw [e']; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit.scalesByUnit_pow hsg n)

def IsAdmissibleMove {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (π : IdealSheaf vk K)
    (T : K') (y : Subalgebra vk.integer K) {σ : Type} (τ : K' → MvPowerSeries σ K') : Prop :=
  (∀ f ∈ y, HasCoeffsIn (y.map (i.restrictScalars vk.integer) : Set K') (τ (i f))) ∧ (∀ m ∈ monomials π y, ScalesByUnit (y.map (i.restrictScalars vk.integer)) τ (i m)) ∧
    ScalesByUnit (⊥ : Subalgebra vk.integer K') τ T

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem isAdmissibleMove_torusPresentation (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hCF : CubeTowers.CubeProperties vk) (hK : CoeffPreservationProperties vk)
    (hT : TorusPresentationProperties vk) (hCh : ChainProperties vk) (hTC : CubeTorusCompat vk)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {y : Subalgebra vk.integer A.K} (hy : y ∈ V) (hzy : Dominates z (y.map (i.restrictScalars vk.integer))) :
    IsAdmissibleMove i A.boundaryIdeal T y c.tor.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨h1, h2, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have hyN : y ∈ normalizedBlowup A.variety s := hS.op.1 hy
  have hEqv := (hCh.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : MapsCoeffsInto A.c.tor.τ y := hEqv y hyN _ (Or.inl rfl)
  have hpt : IsPoint y := isPoint_of_mem_isSeparatedVariety hV (isSeparatedVariety_normalizedBlowup hN hS) hyN
  have hkπ : MapsCoeffsInto A.c.tor.τ (A.F.π RA) := (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv RA hRA
  have hc : HasCoeffsIn (span y {g0}) (A.c.tor.τ g0) := by
    have := hkπ g0 (by rw [hg0]; exact subset_span rfl)
    rw [hg0] at this
    exact hasCoeffsIn_mono (span_subset_span_of_le hyRA.1 subset_span) this
  have hsc := scalesByUnit_of_mem_monomials hK A.boundaryIdeal y A.c.tor.τ A.c.tor.id0 A.c.tor.lev hpt hkeep hAy hg0y hg0ne hc
  rw [htor]
  refine ⟨fun f hf => ?_, fun m hm => h2 y m (hsc m hm), scalesByUnit_bot_of_expansion_eq_C_mul_one_add_X (h3 ())⟩
  have := h1 f y.toSubring.toAddSubgroup (hkeep f hf)
  intro d
  have hd := this d
  rw [Subalgebra.coe_map]
  exact hd

theorem isAdmissibleMove_of_mem_presentationsAt (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hCF : CubeTowers.CubeProperties vk) (hK : CoeffPreservationProperties vk)
    (hIc : IntegralClosureOfIdealProperties vk) (hCh : ChainProperties vk)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {y : Subalgebra vk.integer A.K} (hy : y ∈ V) (hzy : Dominates z (y.map (i.restrictScalars vk.integer)))
    {m' : PresentationFamily C.X} (hm' : m' ∈ c.M) {p : LocalPresentation vk B.K} (hp : p ∈ m'.presentationsAt z) :
    IsAdmissibleMove i A.boundaryIdeal T y p.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  obtain ⟨mB, hmB, hrel⟩ := exists_mem_left_of_forall₂ hS.loc.lifts m' hm'
  have hpB : p ∈ mB.presentationsAt R0 := by
    rw [← hCh.at_dom mB B.F.var hR0 (isLocalSubalgebra_of_mem_isSeparatedVariety hB hV C.var hz) hzR0, ← hrel z hz]; exact hp
  obtain ⟨mA, hmA, hrelA⟩ := exists_mem_left_of_forall₂ hS.cube.lifts mB hmB
  obtain ⟨p₀, hp₀, hind, hfix⟩ := (hrelA R0 hR0).1 p hpB
  have hR0l : CommutativeAlgebra.IsLocalSubalgebra R0 := isLocalSubalgebra_of_mem_isSeparatedVariety hB hV B.F.var hR0
  have hyN : y ∈ normalizedBlowup A.variety s := hS.op.1 hy
  have hyl : CommutativeAlgebra.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_isSeparatedVariety hB hV (isSeparatedVariety_normalizedBlowup hN hS) hyN
  rw [hCh.at_dom mA A.F.var hRA (isLocalSubalgebra_comap i hR0l) (dominates_comap_of_dominates_map i hR0RA)] at hp₀
  have hp₀y : p₀ ∈ mA.presentationsAt y := by rw [hCh.at_dom mA A.F.var hRA hyl hyRA]; exact hp₀
  have hEqv := (hCh.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : MapsCoeffsInto p₀.τ y := hEqv y hyN _ (Or.inr ⟨mA, hmA, hp₀y⟩)
  have hpt : IsPoint y := isPoint_of_mem_isSeparatedVariety hV (isSeparatedVariety_normalizedBlowup hN hS) hyN
  have hc : HasCoeffsIn (span y {g0}) (p₀.τ g0) := by
    have hst := A.c.πst mA hmA RA hRA p₀ hp₀ g0
      (by rw [hI.pull_self A.F.var A.F.idl hRA, hg0]; exact subset_span rfl)
    rw [hI.pull_self A.F.var A.F.idl hRA, hg0] at hst
    have hN' : IsNormal y := (hB.pt hpt).2.1
    have h' : span RA {g0} ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y {g0} := by
      rw [hIc.princ hN']; exact span_subset_span_of_le hyRA.1 subset_span
    have h'' := hIc.mono hyRA.1 h'
    rw [hIc.princ hN'] at h''
    exact hasCoeffsIn_mono h'' hst
  have hsc := scalesByUnit_of_mem_monomials hK A.boundaryIdeal y p₀.τ p₀.id0 p₀.lev hpt hkeep hAy hg0y hg0ne hc
  exact ⟨fun f hf => hasCoeffsIn_map_of_inducesPresentation hind (hkeep f hf), fun m hm => scalesByUnit_map_of_inducesPresentation hind (hsc m hm),
    scalesByUnit_bot_of_expansion_eq_C (hfix ())⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
