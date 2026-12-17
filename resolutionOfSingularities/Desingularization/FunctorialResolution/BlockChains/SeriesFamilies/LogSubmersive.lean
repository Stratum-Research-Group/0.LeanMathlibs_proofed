import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersive
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.ScalingMove
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ScalingMoves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isLogSubmersive_composeList_torus_of_isBallTranslation (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hK : CoeffPreservationProperties k)
    (hA : CoeffSpanProperties k) (hT : HasTorusPresentations k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hTC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible k) (hLogChartBallPresentation : LogChartBallPresentationProperties k) (hSm : LogSubmersiveOfIsUnitLogJacobian k)
    (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') (hgood : ∀ z ∈ C.X, Desingularization.LogRegularModels.IsUnitIn z T → Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal z) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i))
    {σ : Type} [Fintype σ] {x : σ → A.K} {ε : σ → Bool} {τ₀ : SeriesAlgHom k A.K σ} (hL : IsLogCoordSystem A.uniformizerIdeal y x ε τ₀)
    (q : LocalPresentation k B.K) (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e) (hqz : PreservesCoeffs q.τ z) (hTu : Desingularization.LogRegularModels.IsUnitIn z q.T) :
    IsLogSubmersive (Desingularization.LogRegularModels.pullback C.X C.π) z (composeList [c.tor, q]) := by
  classical
  obtain ⟨g0, hg0M, hAy, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have hTUnit : Desingularization.LogRegularModels.IsUnitIn z T := hq.1 ▸ hTu
  have hyz : y.map i ≤ z := hzy.1
  have hCB : Desingularization.LogRegularModels.pullback C.X C.π z = B.uniformizerIdeal z := by rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz]
  have hgz : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback C.X C.π) z := by
    show Nonempty (Desingularization.LogRegularModels.LogCoordinates z (Desingularization.LogRegularModels.pullback C.X C.π z)); rw [hCB]; exact hgood z hz hTUnit
  have hig0z : i g0 ∈ z := hyz (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)
  have hπz : Desingularization.LogRegularModels.pullback C.X C.π z ⊆ z := by
    rw [hC]; intro f hf; obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf; exact z.mul_mem hr hig0z
  have hne : ∃ f ∈ Desingularization.LogRegularModels.pullback C.X C.π z, f ≠ 0 :=
    ⟨i g0, by rw [hC]; exact subset_spanIn rfl, (map_ne_zero i).2 hg0M.2.1⟩
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [c.tor, q]
  have hkt : PreservesCoeffs c.tor.τ z := (hCh.mapsCoeffsInto_of_isMember c C.var C.inv hz (Or.inl rfl)).1
  have hkl : ∀ p ∈ [c.tor, q], PreservesCoeffs p.τ z := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hkt
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hqz
      · exact absurd hp (List.not_mem_nil)
  have hkw : PreservesCoeffs (composeList [c.tor, q]).τ z := hA.word_keeps [c.tor, q] z.zero_mem hkl
  have hkτ : PreservesCoeffs τ z := fun f hf => by rw [hτ]; exact hkw f hf
  have hGt := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isScalingMove_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy
  have hst : MapsToUnitMultiple z c.tor.τ (i g0) := mapsToUnitMultiple_mono hyz (hGt.2.1 g0 hg0M)
  have hsq : MapsToUnitMultiple z q.τ (i g0) := mapsToUnitMultiple_ball hLogChartBallPresentation i A.uniformizerIdeal T y z hyz hTz hL q e hq (hL.scales g0 hg0M)
  have hsl : ∀ p ∈ [c.tor, q], MapsToUnitMultiple z p.τ (i g0) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hst
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hsq
      · exact absurd hp (List.not_mem_nil)
  obtain ⟨u, hu, -, hwu⟩ := hA.word_scales [c.tor, q] hkl hsl
  have hcoef : HasCoeffsIn (Desingularization.LogRegularModels.spanIn z {i g0}) (τ (i g0)) := by
    intro d; rw [hτ, hwu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨coeff d u, hu d, mul_comm _ _⟩
  have hrad : ∀ f ∈ Desingularization.LogRegularModels.pullback C.X C.π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback C.X C.π z)) (τ f) := by
    rw [hC]; intro f hf
    have := hK.kspan τ hkτ (by rintro f rfl; exact hcoef) f hf
    have hsr : Desingularization.LogRegularModels.spanIn z {i g0} ⊆ Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.spanIn z {i g0}) := by
      intro w hw
      refine ⟨?_, 1, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hw; exact z.mul_mem hr hig0z
      · rw [pow_one]; exact subset_spanIn hw
    exact hasCoeffsIn_mono hsr this
  have htr : Algebra.trdeg k B.K = ((Fintype.card (σ ⊕ Unit) : ℕ) : Cardinal) := by
    rw [trdeg_eq_trdeg_add_one_of_adjoin i T hS.cube.indep hS.cube.gen, hL.card, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
      Nat.cast_one]
  have hmono : ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, i m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z := by
    intro m hm
    have hg0π : g0 ∈ A.uniformizerIdeal y := by rw [hAy]; exact subset_spanIn rfl
    obtain ⟨-, n', hn'⟩ := hm.2.2 hg0π
    obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton_iff.1 hn'
    refine mem_monomials_of_pow_mem_spanIn hC hig0z (hyz (Subalgebra.mem_map.2 ⟨m, hm.1, rfl⟩)) ((map_ne_zero i).2 hm.2.1) n' ?_
    rw [← map_pow, hr', map_mul]
    exact mem_spanIn_singleton_iff.2 ⟨i r, hyz (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
  have hεc : ∀ r : σ ⊕ Unit, if Sum.elim ε (fun _ => true) r then
      ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, Sum.elim (fun j => i (x j)) (fun _ => T) r = m / m'
      else Sum.elim (fun j => i (x j)) (fun _ => T) r ∈ z := by
    rintro (j | _)
    · have hm := hL.mem j
      show if ε j = true then ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, i (x j) = m / m'
        else i (x j) ∈ z
      by_cases hε : ε j = true
      · rw [if_pos hε] at hm ⊢
        obtain ⟨m, hm1, m', hm2, hx⟩ := hm
        exact ⟨i m, hmono m hm1, i m', hmono m' hm2, by rw [hx, map_div₀]⟩
      · rw [if_neg hε] at hm ⊢
        exact hyz (Subalgebra.mem_map.2 ⟨_, hm, rfl⟩)
    · show ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, T = m / m'
      exact ⟨T, mem_monomials_of_pow_mem_spanIn hC hig0z hTz hT0 n hn, 1, mem_monomials_of_pow_mem_spanIn hC hig0z z.one_mem one_ne_zero 1
        (by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨i g0, hig0z, (mul_one _).symm⟩), (div_one T).symm⟩
  have hx0 : ∀ j, ε j = true → i (x j) ≠ 0 := by
    intro j hε
    have hm := hL.mem j
    rw [if_pos hε] at hm
    obtain ⟨m, hm1, m', hm2, hx⟩ := hm
    rw [hx, map_div₀]
    exact div_ne_zero ((map_ne_zero i).2 hm1.2.1) ((map_ne_zero i).2 hm2.2.1)
  have hqfix : q.τ T = MvPowerSeries.C T := by have := q.expand_radius; rw [hq.1] at this; exact this
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨-, -, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have h3' : ∃ s1 : Fin c.tor.N, c.tor.τ T = MvPowerSeries.C T * (1 + MvPowerSeries.X s1) := by
    rw [htor]; exact ⟨s0 (), h3 ()⟩
  obtain ⟨s1, htT⟩ := h3'
  have hdet := isUnitIn_det_logJacobian_torus_ball c.tor q e (fun j => i (x j)) ε T z s1 hTUnit hx0 hq.2 hqfix htT τ hτ
  exact hSm (Desingularization.LogRegularModels.pullback C.X C.π) z (composeList [c.tor, q]) τ (Sum.elim (fun j => i (x j)) (fun _ => T))
    (Sum.elim ε (fun _ => true)) (Sum.elim (fun j => ballVar c.tor q (e.symm j)) (fun _ => torusVar c.tor q s1))
    (isPoint_of_mem_variety hV C.var hz) hgz hπz hne (fun f => hτ f) hτm hkτ hrad htr hεc hdet
end Desingularization.SemistableReduction.BallFamilies.ScalingMoves
