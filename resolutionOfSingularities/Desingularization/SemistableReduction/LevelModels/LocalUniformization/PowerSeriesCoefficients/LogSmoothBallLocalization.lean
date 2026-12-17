import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem mem_monomials_of_pow_mem_span {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} {g m : K}
    (hC : π z = span z {g}) (hg : g ∈ z) (hm : m ∈ z) (hm0 : m ≠ 0) (n : ℕ) (hn : g ^ n ∈ span z {m}) :
    m ∈ monomials π z := by
  refine ⟨hm, hm0, ?_⟩
  rw [hC]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx
  refine ⟨z.mul_mem hr hg, n, ?_⟩
  obtain ⟨s, hs, hs'⟩ := mem_span_singleton_iff.1 hn
  rw [mul_pow, hs']
  exact mem_span_singleton_iff.2 ⟨r ^ n * s, z.mul_mem (z.pow_mem hr n) hs, by ring⟩

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem logSmooth_pullback_expansionOfList_of_isBallLocalization (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hCF : CubeTowers.CubeProperties vk) (hK : CoeffPreservationProperties vk)
    (hA : CoeffSpanProperties vk) (hT : TorusPresentationProperties vk) (hCh : ChainProperties vk) (hTC : CubeTorusCompat vk) (hBallPresentationProperties : BallPresentationProperties vk) (hSm : LogSubmersiveOfUnitLogJacobian vk)
    (hS : IsBallLocalization A B i T N s V C c J') (hgood : ∀ z ∈ C.X, IsUnitIn z T → HasLogCoordinates B.boundaryIdeal z) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {y : Subalgebra vk.integer A.K} (hy : y ∈ V) (hzy : Dominates z (y.map (i.restrictScalars vk.integer)))
    {σ : Type} [Fintype σ] {x : σ → A.K} {ε : σ → Bool} {τ₀ : PowerSeriesHom vk A.K σ} (hL : IsLogCoordSystem A.boundaryIdeal y x ε τ₀)
    (q : LocalPresentation vk B.K) (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e) (hqz : MapsCoeffsInto q.τ z) (hTu : IsUnitIn z q.T)
    (hlevw : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList [c.tor, q]).τ) :
    LogSubmersive (pullback C.X C.π) z (expansionOfList [c.tor, q]) := by
  classical
  obtain ⟨g0, hg0M, hAy, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have hTUnit : IsUnitIn z T := hq.1 ▸ hTu
  have hyz : y.map (i.restrictScalars vk.integer) ≤ z := hzy.1
  have hCB : pullback C.X C.π z = B.boundaryIdeal z := by rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz]
  have hgz : HasLogCoordinates (pullback C.X C.π) z := by
    show Nonempty (LogCoordinates z (pullback C.X C.π z)); rw [hCB]; exact hgood z hz hTUnit
  have hig0z : i g0 ∈ z := hyz (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)
  have hπz : pullback C.X C.π z ⊆ z := by
    rw [hC]; intro f hf; obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hf; exact z.mul_mem hr hig0z
  have hne : ∃ f ∈ pullback C.X C.π z, f ≠ 0 :=
    ⟨i g0, by rw [hC]; exact subset_span rfl, (map_ne_zero i).2 hg0M.2.1⟩
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [c.tor, q]
  have hkt : MapsCoeffsInto c.tor.τ z := (hCh.mapsCoeffsInto_of_isMember c C.var C.inv hz (Or.inl rfl)).1
  have hkl : ∀ p ∈ [c.tor, q], MapsCoeffsInto p.τ z := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hkt
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hqz
      · exact absurd hp (List.not_mem_nil)
  have hkw : MapsCoeffsInto (expansionOfList [c.tor, q]).τ z := hA.word_keeps [c.tor, q] z.zero_mem hkl
  have hkτ : MapsCoeffsInto τ z := fun f hf => by rw [hτ]; exact hkw f hf
  have hGt := isAdmissibleMove_torusPresentation hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy
  have hst : ScalesByUnit z c.tor.τ (i g0) := scalesByUnit_mono hyz (hGt.2.1 g0 hg0M)
  have hsq : ScalesByUnit z q.τ (i g0) := scalesByUnit_of_isBallTranslation hBallPresentationProperties i A.boundaryIdeal T y z hyz hTz hL q e hq (hL.scales g0 hg0M)
  have hsl : ∀ p ∈ [c.tor, q], ScalesByUnit z p.τ (i g0) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hst
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hsq
      · exact absurd hp (List.not_mem_nil)
  obtain ⟨u, hu, -, hwu⟩ := hA.word_scales [c.tor, q] hkl hsl
  have hcoef : HasCoeffsIn (span z {i g0}) (τ (i g0)) := by
    intro d; rw [hτ, hwu, coeff_C_mul]; exact mem_span_singleton_iff.2 ⟨coeff d u, hu d, mul_comm _ _⟩
  have hrad : ∀ f ∈ pullback C.X C.π z, HasCoeffsIn (radical z (pullback C.X C.π z)) (τ f) := by
    rw [hC]; intro f hf
    have := hK.kspan τ hkτ (by rintro f rfl; exact hcoef) f hf
    have hsr : span z {i g0} ⊆ radical z (span z {i g0}) := by
      intro w hw
      refine ⟨?_, 1, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hw; exact z.mul_mem hr hig0z
      · rw [pow_one]; exact subset_span hw
    exact hasCoeffsIn_mono hsr this
  have htr : Algebra.trdeg k B.K = ((Fintype.card (σ ⊕ Unit) : ℕ) : Cardinal) := by
    rw [trdeg_eq_trdeg_add_one_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen, hL.card, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
      Nat.cast_one]
  have hmono : ∀ m ∈ monomials A.boundaryIdeal y, i m ∈ monomials (pullback C.X C.π) z := by
    intro m hm
    have hg0π : g0 ∈ A.boundaryIdeal y := by rw [hAy]; exact subset_span rfl
    obtain ⟨-, n', hn'⟩ := hm.2.2 hg0π
    obtain ⟨r, hr, hr'⟩ := mem_span_singleton_iff.1 hn'
    refine mem_monomials_of_pow_mem_span hC hig0z (hyz (Subalgebra.mem_map.2 ⟨m, hm.1, rfl⟩)) ((map_ne_zero i).2 hm.2.1) n' ?_
    rw [← map_pow, hr', map_mul]
    exact mem_span_singleton_iff.2 ⟨i r, hyz (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
  have hεc : ∀ r : σ ⊕ Unit, if Sum.elim ε (fun _ => true) r then
      ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, Sum.elim (fun j => i (x j)) (fun _ => T) r = m / m'
      else Sum.elim (fun j => i (x j)) (fun _ => T) r ∈ z := by
    rintro (j | _)
    · have hm := hL.mem j
      show if ε j = true then ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, i (x j) = m / m'
        else i (x j) ∈ z
      by_cases hε : ε j = true
      · rw [if_pos hε] at hm ⊢
        obtain ⟨m, hm1, m', hm2, hx⟩ := hm
        exact ⟨i m, hmono m hm1, i m', hmono m' hm2, by rw [hx, map_div₀]⟩
      · rw [if_neg hε] at hm ⊢
        exact hyz (Subalgebra.mem_map.2 ⟨_, hm, rfl⟩)
    · show ∃ m ∈ monomials (pullback C.X C.π) z, ∃ m' ∈ monomials (pullback C.X C.π) z, T = m / m'
      exact ⟨T, mem_monomials_of_pow_mem_span hC hig0z hTz hT0 n hn, 1, mem_monomials_of_pow_mem_span hC hig0z z.one_mem one_ne_zero 1
        (by rw [pow_one]; exact mem_span_singleton_iff.2 ⟨i g0, hig0z, (mul_one _).symm⟩), (div_one T).symm⟩
  have hx0 : ∀ j, ε j = true → i (x j) ≠ 0 := by
    intro j hε
    have hm := hL.mem j
    rw [if_pos hε] at hm
    obtain ⟨m, hm1, m', hm2, hx⟩ := hm
    rw [hx, map_div₀]
    exact div_ne_zero ((map_ne_zero i).2 hm1.2.1) ((map_ne_zero i).2 hm2.2.1)
  have hqfix : q.τ T = MvPowerSeries.C T := by have := q.expansion_radius; rw [hq.1] at this; exact this
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨-, -, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have h3' : ∃ s1 : Fin c.tor.N, c.tor.τ T = MvPowerSeries.C T * (1 + MvPowerSeries.X s1) := by
    rw [htor]; exact ⟨s0 (), h3 ()⟩
  obtain ⟨s1, htT⟩ := h3'
  have hdet := isUnitIn_det_logJacobian c.tor q e (fun j => i (x j)) ε T z s1 hTUnit hx0 hq.2 hqfix htT τ hτ
  exact hSm (pullback C.X C.π) z (expansionOfList [c.tor, q]) τ (Sum.elim (fun j => i (x j)) (fun _ => T))
    (Sum.elim ε (fun _ => true)) (Sum.elim (fun j => wordSecondVar c.tor q (e.symm j)) (fun _ => wordFirstVar c.tor q s1))
    (isPoint_of_mem_isSeparatedVariety hV C.var hz) hgz hπz hne (fun f => hτ f) hτm
    (by rw [show ⇑τ = (expansionOfList [c.tor, q]).τ from funext hτ]; exact hlevw) hkτ hrad htr hεc hdet
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
