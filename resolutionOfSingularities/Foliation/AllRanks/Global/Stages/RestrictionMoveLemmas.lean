import Foliation.AllRanks.Global.Stages.ChartRestrictionStatement
import Foliation.AllRanks.Global.Stages.ChartDataNearPrime
import Foliation.AllRanks.Global.Stages.ChartRingHomExt
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
import Foliation.AllRanks.Global.Stages.ChartIdealUniqueness
import Foliation.AllRanks.Global.Stages.UnitRootExtensionDatumHolds

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

theorem equivInvariantPair_succ_one_cons' {n : ℕ} {b : List ℚ} {c : ℕ × List ℚ} (h : EquivInvariantPair (n, b) c) :
    EquivInvariantPair (n + 1, (1 : ℚ) :: b) c := by
  obtain ⟨k, k', h1, h2⟩ := h
  refine ⟨k, k' + 1, ?_, ?_⟩
  · dsimp only at h1 ⊢
    omega
  · dsimp only at h2 ⊢
    have e : List.replicate k (1 : ℚ) ++ (1 : ℚ) :: b = (1 : ℚ) :: (List.replicate k (1 : ℚ) ++ b) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ,
        List.cons_append]
    rw [e, h2, List.replicate_succ, List.cons_append]

theorem eq_of_equivInvariantPair_of_equivInvariantPair {n : ℕ} {a a' : List ℚ} {b : ℕ × List ℚ} (h : EquivInvariantPair (n, a) b) (h' : EquivInvariantPair (n, a') b) :
    a = a' := by
  obtain ⟨k, k', hk, hl⟩ := h
  obtain ⟨l, l', hl', hll⟩ := h'
  dsimp only at hk hl hl' hll
  have e1 : List.replicate l' (1 : ℚ) ++ (List.replicate k (1 : ℚ) ++ a) =
      List.replicate l' (1 : ℚ) ++ (List.replicate k' (1 : ℚ) ++ b.2) := by rw [hl]
  have e2 : List.replicate k' (1 : ℚ) ++ (List.replicate l (1 : ℚ) ++ a') =
      List.replicate k' (1 : ℚ) ++ (List.replicate l' (1 : ℚ) ++ b.2) := by rw [hll]
  simp only [← List.append_assoc, List.replicate_append_replicate] at e1 e2
  have hkl : l' + k = k' + l := by omega
  rw [hkl, add_comm l' k', ← e2] at e1
  exact List.append_cancel_left e1

theorem isUnit_of_isRootAdjoinTransform' {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] (ι : T →+* T1) {n0 : ℕ}
    {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} {y : T1} {D1 : PointedDatum.{u, u} T1} (hw : 1 ≤ w) (hN : 1 ≤ N)
    (ht : IsRootAdjoinTransform ι n0 v w N D y D1) : IsUnit y := by
  obtain ⟨-, h, Dh, -, -, -, F, hF, D1o, ε, hr, -, -, -, -, hs⟩ := ht
  have hn : 1 ≤ w * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [← hs]
  exact ((Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot (w * N) F hF hn).map (ε : RootAdjoinedRing (w * N) F →+* D1.M)).map D1.π

theorem eq_away_lift_of_algebraMap {M T1 : Type u} [CommRing M] [CommRing T1] (h : M) (g : M →+* T1) (hg : IsUnit (g h))
    (φ : Localization.Away h →+* T1) (hφ : ∀ f, φ (algebraMap M _ f) = g f) (a : Localization.Away h) :
    φ a = IsLocalization.Away.lift (S := Localization.Away h) h hg a := by
  have e : φ = IsLocalization.Away.lift (S := Localization.Away h) h hg :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hφ, localizationAway_lift_algebraMap])
  rw [e]

theorem radicalInChart_pow_F {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) :
    ci.radicalInChart ^ (ci.denominator * ci.exponent) = algebraMap M ci.chartRing ci.radicand := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  exact BlowupChartGenerators.radical_pow ci

theorem inClass_of_isChartTransform_not_isUnit {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsLocalRing T1] (ι : T →+* T1)
    (hι : IsLocalHom ι) {n0 : ℕ} {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) {y : T1}
    {D1 : PointedDatum.{u, u} T1} (ht : IsChartTransform ι n0 v w N D y D1) (hy : ¬ IsUnit y) :
    EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, v) := by
  obtain ⟨-, h, Dh, hhu, hDh, vc, ci, hvc, hci, -, -, Dt, D1c, ε, hr1, -, -, -, -, hD1π, hD1s⟩ := ht
  have hhu' : IsUnit ((ι.comp D.π) h) := hhu
  set pih : Localization.Away h →+* T1 := IsLocalization.Away.lift (S := Localization.Away h) h hhu' with hpih
  have hpa : ∀ f : D.M, pih (algebraMap D.M _ f) = ι (D.π f) := fun f => localizationAway_lift_algebraMap h hhu' f
  have hpi1 : ∀ f : Localization.Away h, D1.π (ε (algebraMap (Localization.Away h) ci.chartRing f)) = pih f := by
    intro f
    have := eq_away_lift_of_algebraMap h (ι.comp D.π) hhu' (D1.π.comp ((ε : ci.chartRing →+* D1.M).comp
      (algebraMap (Localization.Away h) ci.chartRing))) (fun f => hD1π f) f
    exact this
  let P : Ideal (Localization.Away h) := (IsLocalRing.maximalIdeal T1).comap pih
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hmemP : ∀ a, a ∈ P ↔ ¬ IsUnit (pih a) := fun a => by
    show pih a ∈ IsLocalRing.maximalIdeal T1 ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hPq : P.comap (algebraMap D.M (Localization.Away h)) = D.pointIdeal := by
    ext a
    rw [Ideal.mem_comap, hmemP, hpa]
    show _ ↔ D.π a ∈ IsLocalRing.maximalIdeal T
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hRP : (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh).ideal ≤ P := by
    show D.Δ.ideal.map _ ≤ P
    rw [Ideal.map_le_iff_le_comap, hPq]
    exact relIdeal_le_pointIdeal D hD
  have hRL3 : AnyUniverse.InvariantBaseChange.{u} := AnyUniverse.invariantBaseChange
  unfold AnyUniverse.InvariantBaseChange at hRL3
  have h3 := @hRL3 D.M (Localization.Away h) _ _ D.Δ (algebraMap D.M (Localization.Away h)) Dh D.pointIdeal P hD.1
    hci.1 hDh (pointIdeal_isPrime D) (relIdeal_le_pointIdeal D hD) hP hPq
  obtain ⟨hle, -, htriv⟩ := chartHypotheses_at_prime' hci P hP hRP
  rw [h3.2.1] at hle htriv
  rcases hle with heq | hlt
  · rw [heq]
    exact hvc
  · exfalso
    apply hy
    obtain ⟨f, hf, hfP⟩ := Set.not_subset.mp (htriv hlt (ci.exponent : ℚ))
    have hw : 1 ≤ ci.denominator := hci.2.1
    have hf' : f ∈ ci.reesIdeal (((ci.denominator * ci.exponent : ℕ) : ℚ) / ci.denominator) := by
      have e : (((ci.denominator * ci.exponent : ℕ) : ℚ) / ci.denominator) = (ci.exponent : ℚ) := by
        have : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
        push_cast
        field_simp
      rw [e]
      exact hf
    have hmem := BlowupChartGenerators.ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw (ci.denominator * ci.exponent) f hf'
    have e1 := congrArg (fun m => D1.π (ε m)) (radicalInChart_pow_mul_eq_algebraMap ci f (ci.denominator * ci.exponent) hmem)
    simp only [_root_.map_mul, _root_.map_pow] at e1
    rw [hD1s, hpi1] at e1
    have hu : IsUnit (pih f) := by
      by_contra hc
      exact hfP ((hmemP f).mpr hc)
    rw [← e1] at hu
    have hwN : ci.denominator * ci.exponent ≠ 0 := Nat.mul_ne_zero (by omega) (by have := hci.2.2.1; omega)
    exact (isUnit_pow_iff hwN).mp (isUnit_of_mul_isUnit_left hu)

section Recomb

variable {M : Type u} [CommRing M] {r : ℕ}

theorem first_exponent_eq_one_of_hyp {Δ : DerivationDatum M} {hr : Δ.rank = r} {v' : List ℚ} (c : BlowupChartData M r) (hc : c.ChartHypotheses Δ hr (1 :: v')) :
    ∃ h0 : 0 < c.numContacts, c.invariant ⟨0, h0⟩ = 1 := by
  have e : (1 : ℚ) :: v' = List.ofFn c.invariant := hc.2.2.2.1
  rcases c with ⟨_ | p, k, a, x, Y, β, w, N, wa, SJ, F⟩
  · simp at e
  · rw [List.ofFn_succ] at e
    refine ⟨Nat.succ_pos p, ?_⟩
    rw [Fin.mk_zero]
    exact (List.cons.inj e).1.symm

theorem exists_hyp_recombine_F {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (c co : BlowupChartData M r) (hc : c.ChartHypotheses Δ hr v)
    (hco : co.ChartHypotheses Δ hr v) (F' : M) (hF : F' ∈ c.reesIdeal c.exponent) :
    ∃ cs : BlowupChartData M r, cs.ChartHypotheses Δ hr v ∧ cs.denominator = c.denominator ∧ cs.exponent = c.exponent ∧ cs.radicand = F' ∧ (∀ e, cs.reesIdeal e = c.reesIdeal e) ∧
      ∀ (h0 : 0 < cs.numContacts) (h0' : 0 < co.numContacts), cs.contact ⟨0, h0⟩ = co.contact ⟨0, h0'⟩ := by
  obtain ⟨hp, hk, H⟩ := hyp_recombine_contacts c co hc hco
  exact ⟨_, chartHypotheses_withRadicand _ Δ hr v H F' hF, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

end Recomb

end Foliation.AllRanks.Global.Stages

end
