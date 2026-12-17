import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogJacobian
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EssentiallyFiniteTypePoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem mem_monomials_of_pow_mem_spanIn {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {z : Subalgebra k K} {g m : K}
    (hC : π z = spanIn z {g}) (hg : g ∈ z) (hm : m ∈ z) (hm0 : m ≠ 0) (n : ℕ) (hn : g ^ n ∈ spanIn z {m}) :
    m ∈ monomials π z := by
  refine ⟨hm, hm0, ?_⟩
  rw [hC]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  refine ⟨z.mul_mem hr hg, n, ?_⟩
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton_iff.1 hn
  rw [mul_pow, hs']
  exact mem_spanIn_singleton_iff.2 ⟨r ^ n * s, z.mul_mem (z.pow_mem hr n) hs, by ring⟩

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isLogSmooth_wordExpansion_torus_ball [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hCh : ChainProperties k) (hTC : TorusActsOnCube k) (hBallTranslationProperties : BallTranslationProperties k) (hSm : LogSubmersiveOfLogJacobianUnit k)
    (hS : IsBallLocalization A B i T N s V C c J') (hgood : ∀ z ∈ C.X, IsUnitIn z T → IsLogRegular B.boundaryIdeal z) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i))
    {σ : Type} [Fintype σ] {x : σ → A.K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k A.K σ} (hL : IsLogCoordinateSystem A.boundaryIdeal y x ε τ₀)
    (q : LocalPresentation k B.K) (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e) (hqz : Preserves q.τ z) (hTu : IsUnitIn z q.T) :
    IsLogSubmersive (pullback C.X C.π) z (wordExpansion [c.tor, q]) := by
  classical
  obtain ⟨g0, hg0M, hAy, hC, hTz, hT0, ⟨n, hn⟩, -⟩ := exists_boundaryIdeal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have hTUnit : IsUnitIn z T := hq.1 ▸ hTu
  have hyz : y.map i ≤ z := hzy.1
  have hCB : pullback C.X C.π z = B.boundaryIdeal z := by rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz]
  have hgz : IsLogRegular (pullback C.X C.π) z := by
    show Nonempty (LogCoordinates z (pullback C.X C.π z)); rw [hCB]; exact hgood z hz hTUnit
  have hig0z : i g0 ∈ z := hyz (Subalgebra.mem_map.2 ⟨g0, hg0M.1, rfl⟩)
  have hπz : pullback C.X C.π z ⊆ z := by
    rw [hC]; intro f hf; obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf; exact z.mul_mem hr hig0z
  have hne : ∃ f ∈ pullback C.X C.π z, f ≠ 0 :=
    ⟨i g0, by rw [hC]; exact subset_spanIn rfl, (map_ne_zero i).2 hg0M.2.1⟩
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [c.tor, q]
  have hkt : Preserves c.tor.τ z := (hCh.mapsCoeffsInto_of_isMember c C.var C.inv hz (Or.inl rfl)).1
  have hkl : ∀ p ∈ [c.tor, q], Preserves p.τ z := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hkt
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hqz
      · exact absurd hp (List.not_mem_nil)
  have hkw : Preserves (wordExpansion [c.tor, q]).τ z := hA.word_keeps [c.tor, q] z.zero_mem hkl
  have hkτ : Preserves τ z := fun f hf => by rw [hτ]; exact hkw f hf
  have hGt := keepsAndScalesMonomials_torus hB hV hI hN hCF hK hT hCh hTC hS hz hy hzy
  have hst : IsUnitMultiple z c.tor.τ (i g0) := isUnitMultiple_mono hyz (hGt.2.1 g0 hg0M)
  have hsq : IsUnitMultiple z q.τ (i g0) := isUnitMultiple_map_of_isBallTranslation hBallTranslationProperties i A.boundaryIdeal T y z hyz hTz hL q e hq (hL.scales g0 hg0M)
  have hsl : ∀ p ∈ [c.tor, q], IsUnitMultiple z p.τ (i g0) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hst
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hsq
      · exact absurd hp (List.not_mem_nil)
  obtain ⟨u, hu, -, hwu⟩ := hA.word_scales [c.tor, q] hkl hsl
  have hcoef : HasCoeffsIn (spanIn z {i g0}) (τ (i g0)) := by
    intro d; rw [hτ, hwu, coeff_C_mul]; exact mem_spanIn_singleton_iff.2 ⟨coeff d u, hu d, mul_comm _ _⟩
  have hrad : ∀ f ∈ pullback C.X C.π z, HasCoeffsIn (radicalIn z (pullback C.X C.π z)) (τ f) := by
    rw [hC]; intro f hf
    have := hK.kspan τ hkτ (by rintro f rfl; exact hcoef) f hf
    have hsr : spanIn z {i g0} ⊆ radicalIn z (spanIn z {i g0}) := by
      intro w hw
      refine ⟨?_, 1, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hw; exact z.mul_mem hr hig0z
      · rw [pow_one]; exact subset_spanIn hw
    exact hasCoeffsIn_mono hsr this
  have htr : HasPDegree (ringExpChar B.K) B.K (Fintype.card (σ ⊕ Unit)) := by
    obtain ⟨affineChart, hA0, hyA0, -⟩ := hS.op.2 y hy
    haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hB (⟨affineChart, hA0, hyA0⟩ : IsPoint y)
    haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.essFiniteType_of_isPoint hB (isPoint_of_mem_of_isNormalSeparatedVariety hV C.var hz)
    have e1 : Algebra.trdeg k B.K = ((1 : ℕ) : Cardinal) + Algebra.trdeg k A.K := by
      rw [trdeg_eq_trdeg_add_one_of_adjoin_eq_top i T hS.cube.indep hS.cube.gen, add_comm, Nat.cast_one]
    have h1 := ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := B.K) (K' := A.K) (m := 1) e1).2 hL.card
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
    exact h1
  have hmono : ∀ m ∈ monomials A.boundaryIdeal y, i m ∈ monomials (pullback C.X C.π) z := by
    intro m hm
    have hg0π : g0 ∈ A.boundaryIdeal y := by rw [hAy]; exact subset_spanIn rfl
    obtain ⟨-, n', hn'⟩ := hm.2.2 hg0π
    obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton_iff.1 hn'
    refine mem_monomials_of_pow_mem_spanIn hC hig0z (hyz (Subalgebra.mem_map.2 ⟨m, hm.1, rfl⟩)) ((map_ne_zero i).2 hm.2.1) n' ?_
    rw [← map_pow, hr', map_mul]
    exact mem_spanIn_singleton_iff.2 ⟨i r, hyz (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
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
      exact ⟨T, mem_monomials_of_pow_mem_spanIn hC hig0z hTz hT0 n hn, 1, mem_monomials_of_pow_mem_spanIn hC hig0z z.one_mem one_ne_zero 1
        (by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨i g0, hig0z, (mul_one _).symm⟩), (div_one T).symm⟩
  have hx0 : ∀ j, ε j = true → i (x j) ≠ 0 := by
    intro j hε
    have hm := hL.mem j
    rw [if_pos hε] at hm
    obtain ⟨m, hm1, m', hm2, hx⟩ := hm
    rw [hx, map_div₀]
    exact div_ne_zero ((map_ne_zero i).2 hm1.2.1) ((map_ne_zero i).2 hm2.2.1)
  have hqfix : q.τ T = MvPowerSeries.C T := by have := q.apply_radius; rw [hq.1] at this; exact this
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨-, -, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have h3' : ∃ s1 : Fin c.tor.N, c.tor.τ T = MvPowerSeries.C T * (1 + MvPowerSeries.X s1) := by
    rw [htor]; exact ⟨s0 (), h3 ()⟩
  obtain ⟨s1, htT⟩ := h3'
  have hdet := isUnitIn_det_logJacobian_wordExpansion c.tor q e (fun j => i (x j)) ε T z s1 hTUnit hx0 hq.2 hqfix htT τ hτ
  exact hSm (pullback C.X C.π) z (wordExpansion [c.tor, q]) τ (Sum.elim (fun j => i (x j)) (fun _ => T))
    (Sum.elim ε (fun _ => true)) (Sum.elim (fun j => wordBallVar c.tor q (e.symm j)) (fun _ => wordTorusVar c.tor q s1))
    (isPoint_of_mem_of_isNormalSeparatedVariety hV C.var hz) hgz hπz hne (fun f => hτ f) hτm hkτ hrad htr hεc hdet
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
