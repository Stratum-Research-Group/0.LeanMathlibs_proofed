import LargeCharacteristic.Mixed.LogStage.Stage
import LargeCharacteristic.Mixed.GoodSet
import LargeCharacteristic.Mixed.LogStage.PhaseOneSupport
import LargeCharacteristic.Mixed.LogStage.PhaseOneFinite
import LargeCharacteristic.Stage.PhaseOneEnd
import LargeCharacteristic.Excellent.LocalOnSpec

noncomputable section

universe u

open scoped Classical

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {p₀ d : ℕ} (LI : LogStageInvariant.{u} p₀ d) {X : Scheme.{u}}

theorem logPhaseOne_weights_ne_zero (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (U : X.affineOpens) (q : Ideal (st.affine U).algebra) [q.IsPrime]
    (hpt : (st.affine U).IsPoint q) (hact : ∃ j ∈ vert, (st.affine U).tauElem j ∈ q)
    (hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q)) :
    LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0 := by
  intro hw
  obtain ⟨h1, -, -, -, -, h12, hV3, -⟩ := hst U
  obtain ⟨hLL, -⟩ := h12 q hpt hact
  obtain ⟨y', hy', hy'e, hnreg⟩ := LI.supp _ _ hLL hmu hw
  have _ : IsNoetherianRing Γ(X, U) := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  have _ : Algebra.FiniteType Γ(X, U) (st.affine U).algebra := (Subalgebra.fg_iff_finiteType _).1 h1
  have _ : IsNoetherianRing (st.affine U).algebra :=
    Algebra.FiniteType.isNoetherianRing Γ(X, U) (st.affine U).algebra
  have hS := (st.affine U).algebra_isGraded
  have hyq : y'.comap (algebraMap (st.affine U).algebra (Localization.AtPrime q)) ≤ q := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x).1
      (IsLocalRing.le_maximalIdeal hy'.ne_top hx)
  have hnoτ : ∀ j ∈ vert, (st.affine U).tauElem j ∉
      y'.comap (algebraMap (st.affine U).algebra (Localization.AtPrime q)) := fun j hj hjy =>
    hy'e ⟨j, hj, hyq hjy⟩ hjy
  obtain ⟨hcp, hch, hcdeg⟩ :=
    homogeneousCore_isPrime hS (y'.comap (algebraMap (st.affine U).algebra (Localization.AtPrime q)))
  have hcpt : (st.affine U).IsPoint
      (homogeneousCore (y'.comap (algebraMap (st.affine U).algebra (Localization.AtPrime q)))) := by
    refine ⟨hcp, hch, ?_⟩
    show (st.affine U).lam ∈ degreeSet _
    rw [hcdeg]
    exact degreeSet_antitone hyq hpt.2.2
  have hreg := (hV3 _ hcpt fun j hj h => hnoτ j hj (homogeneousCore_le _ h)).1
  have hregy := phaseOneSupport_isRegularLocalRing hS
    (y'.comap (algebraMap (st.affine U).algebra (Localization.AtPrime q))) hreg
  exact hnreg (IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization q.primeCompl y').toRingEquiv)

theorem logPhaseOne_finite (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀)) :
    (logIoSet LI st vert).Finite ∧
      ∀ v, 1 < logIoMu v → (logEpSet LI st vert v).Finite := by
  exact logPhaseOneFinite_main LI hX st vert _ _ hst fun U q _ hpt hact hmu =>
    logPhaseOne_weights_ne_zero LI hX hres U₀ hU₀ st vert hst U q hpt hact hmu

theorem logPhaseOneEnd_tau_independent {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    (st : AffineStage R r) (hS1 : st.S1) (hS5 : st.S5) (q : Ideal st.algebra) [q.IsPrime]
    (hq : st.IsPoint q) [IsDomain (Localization.AtPrime q)] (a : Fin r → Localization.AtPrime q)
    (hsum : (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
        a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
      maximalIdeal (Localization.AtPrime q) ^ 2) (j : Fin r) (hj : st.tauElem j ∈ q) :
    a j ∈ maximalIdeal (Localization.AtPrime q) := by
  set L := phaseOneEnd_evenGroup st q with hLdef
  have hL : degreeGroup q ≤ L := fun l hl j hj =>
    phaseOne_degreeGroup_even st hS5 q hq j hj l hl
  set J := Finset.univ.filter (fun j => st.tauElem j ∈ q) with hJ
  let c : Fin r → (Fin r → ℤ) ⧸ L := fun j => QuotientAddGroup.mk (Pi.single j 1)
  have hc : ∀ i ∈ J, ∀ i' ∈ J, c i = c i' → i = i' := by
    intro i hi i' hi' h
    by_contra hne
    have hmem : Pi.single i (1 : ℤ) - Pi.single i' 1 ∈ L := by
      have := (QuotientAddGroup.eq (s := L)).1 h.symm
      simpa [sub_eq_neg_add] using this
    have hiq : st.tauElem i ∈ q := (Finset.mem_filter.1 hi).2
    have := hmem i hiq
    simp [hne] at this
  let y : (Fin r → ℤ) ⧸ L → Localization.AtPrime q := fun cc =>
    ∑ i ∈ J.filter (fun i => c i = cc), a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i)
  have hsumy : ∑ cc ∈ J.image c, y cc =
      ∑ i ∈ J, a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i) :=
    Finset.sum_image' _ (fun _ _ => rfl)
  have hy : ∀ cc ∈ J.image c, y cc ∈ Ideal.span {x | ∃ h : st.algebra, h ∈ q ∧ ∃ l,
      (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = cc ∧
          algebraMap st.algebra (Localization.AtPrime q) h = x} := by
    intro cc _
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    obtain ⟨hiJ, hci⟩ := Finset.mem_filter.1 hi
    exact ⟨st.tauElem i, (Finset.mem_filter.1 hiJ).2, Pi.single i 1,
      Laurent.monomial_isHomogeneousOfDegree _ _, hci, rfl⟩
  have hjJ : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have hall := mem_maximalIdeal_sq_of_sum_mem (st.algebra_isGraded) q hq.2.1 L hL (J.image c) y hy
    (by rw [hsumy]; exact hsum) (c j) (Finset.mem_image_of_mem _ hjJ)
  have hyj : y (c j) = a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) := by
    have : J.filter (fun i => c i = c j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hc i h.1 j hjJ h.2, fun h => by subst h; exact ⟨hjJ, rfl⟩⟩
    simp only [y, this, Finset.sum_singleton]
  rw [hyj] at hall
  by_contra hnot
  have hu : IsUnit (a j) := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hnot) |> not_not.1
  apply phaseOne_tau_notMem_sq st hS1 hS5 q hq j hj
  obtain ⟨v, hv⟩ := hu
  have : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) =
      (↑v⁻¹ : Localization.AtPrime q) *
        (a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) := by
    rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hall

theorem logPhaseOne_end_isLogPhaseTwo (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (hmu : ∀ v ∈ logIoSet LI st vert, logIoMu v = 1) :
    IsLogPhaseTwo st (U₀ : Set X) (goodSetBad U₀) := by
  intro U
  obtain ⟨h1, h2, h3, h4, h5, h12, hV3, h7⟩ := hst U
  have _ : IsNoetherianRing Γ(X, U) := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  refine ⟨h1, h2, h3, h4, ?_, h7⟩
  intro q _ hq
  by_cases hact : ∃ j ∈ vert, (st.affine U).tauElem j ∈ q
  · obtain ⟨hLL, -⟩ := h12 q hq hact
    have _ : IsDomain (Localization.AtPrime q) := hLL.isDomain
    have hmu1 : LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) = 1 :=
      hmu _ ⟨U, q, inferInstance, hq, hact, rfl⟩
    exact ⟨((LI.reg _ _ hLL).1 hmu1).1, fun a hsum j hj =>
      logPhaseOneEnd_tau_independent (st.affine U) h1 h5 q hq a hsum j hj⟩
  · push Not at hact
    exact hV3 q hq hact

end LargeCharacteristic.Mixed

end

