import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.CharZero.FieldExcellentRegular

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

private theorem excellentPowerSeries_completion_equiv {O O' : Type u} [CommRing O] [CommRing O']
    [IsLocalRing O] [IsLocalRing O'] (e : O ≃+* O') :
    ∃ E : AdicCompletion (maximalIdeal O) O ≃+* AdicCompletion (maximalIdeal O') O',
      ∀ a : O, E (AdicCompletion.of (maximalIdeal O) O a) =
        AdicCompletion.of (maximalIdeal O') O' (e a) := by
  have hm : (maximalIdeal O).map e = maximalIdeal O' := by
    ext y
    rw [Ideal.mem_map_of_equiv, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hu
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
      exact hx (by simpa using hu.map (e.symm : O' →+* O))
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hy (by simpa using hu.map (e : O →+* O'))
  have hpow : ∀ n : ℕ, maximalIdeal O' ^ n = (maximalIdeal O ^ n).map (e : O →+* O') := by
    intro n
    rw [Ideal.map_pow]
    exact congrArg (· ^ n) hm.symm
  let φ : ∀ n : ℕ, O ⧸ maximalIdeal O ^ n ≃+* O' ⧸ maximalIdeal O' ^ n := fun n =>
    Ideal.quotientEquiv _ _ e (hpow n)
  have hφ : ∀ {a b : ℕ} (hab : a ≤ b) (x : O ⧸ maximalIdeal O ^ b),
      φ a (Ideal.Quotient.factorPow (maximalIdeal O) hab x) =
        Ideal.Quotient.factorPow (maximalIdeal O') hab (φ b x) := by
    intro a b hab x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [φ, Ideal.quotientEquiv_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  obtain ⟨E, hE⟩ := weightedRees_adicCompletion_ringEquiv (maximalIdeal O) (maximalIdeal O') φ hφ
  refine ⟨E, fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [hE, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  simp only [φ, Ideal.quotientEquiv_mk]

private theorem excellentPowerSeries_regular {C B : Type u} [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] [CommRing B] [Algebra C B]
    [Algebra.FiniteType C B] (q : Ideal B) [q.IsPrime] (A : Type u) [CommRing A] [IsLocalRing A]
    [Algebra B A] [IsLocalization.AtPrime A q] (y : Ideal (AdicCompletion (maximalIdeal A) A))
    [y.IsPrime] (hy : y.comap (algebraMap B (AdicCompletion (maximalIdeal A) A)) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  let e₀ := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) A
  obtain ⟨E, hE⟩ := excellentPowerSeries_completion_equiv e₀.toRingEquiv
  have hYB : (y.comap E).comap (algebraMap B
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = ⊥ := by
    rw [← hy]
    ext b
    simp only [Ideal.mem_comap, AdicCompletion.algebraMap_apply]
    rw [hE]
    rw [show e₀.toRingEquiv (algebraMap B (Localization.AtPrime q) b) = algebraMap B A b from
      e₀.commutes b]
  have h := Mixed.gRingMixed_completedFibre_complete (C := C) (E := B) q (y.comap E)
  rw [hYB, Ideal.map_bot] at h
  have h2 : IsRegularLocalRing (Localization.AtPrime (y.comap E)) :=
    IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _)
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (y.comap E)) (Localization.AtPrime y) E (E.map_primeCompl_comap_eq y))

theorem excellentPowerSeries_isGRing_of_isAdicComplete (C : Type u) [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] : IsGRing C :=
  Excellent.gRingPolynomialReduction_isGRing fun _ _ _ _ _ q _ A _ _ _ _ y _ hy =>
    excellentPowerSeries_regular (C := C) q A y hy

theorem excellentPowerSeries_isExcellentRing_of_complete_of_isJTwoRing (C : Type u) [CommRing C]
    [IsLocalRing C] [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C]
    (hJ : IsJTwoRing C) : IsExcellentRing C :=
  ⟨inferInstance, excellentPowerSeries_isGRing_of_isAdicComplete C, hJ,
    Mixed.completeCatenary_isUniversallyCatenaryRing C⟩

private theorem excellentPowerSeries_exists_minor {S : Type u} [CommRing S] (Q : Ideal S) [Q.IsPrime]
    {N h : ℕ} (G : Fin N → S) (hG : ∀ l, G l ∈ Q)
    (hspan : Q.map (algebraMap S (Localization.AtPrime Q)) =
      Ideal.span (Set.range fun l => algebraMap S (Localization.AtPrime Q) (G l)))
    (d : Fin N → S →+ S) (hd : ∀ i a b, d i (a * b) = a * d i b + b * d i a)
    (hdet : (Matrix.of fun i l => d i (G l)).det ∉ Q) (g : Fin h → S) (hg : ∀ j, g j ∈ Q)
    (hind : ∀ a : Fin h → Localization.AtPrime Q,
      ∑ j, a j * algebraMap S (Localization.AtPrime Q) (g j) ∈
        maximalIdeal (Localization.AtPrime Q) ^ 2 → ∀ j, a j ∈ maximalIdeal (Localization.AtPrime Q)) :
    ∃ e : Fin h → Fin N, (Matrix.of fun i j => d (e i) (g j)).det ∉ Q := by
  classical
  let ρ : S →+* ResidueField (Localization.AtPrime Q) :=
    (IsLocalRing.residue (Localization.AtPrime Q)).comp (algebraMap S (Localization.AtPrime Q))
  have hρ : ∀ x, ρ x = 0 ↔ x ∈ Q := by
    intro x
    simp only [ρ, RingHom.comp_apply, residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q x
  have hDQ : ∀ x ∈ Q, ∀ y i, ρ (d i (y * x)) = ρ y * ρ (d i x) := by
    intro x hx y i
    rw [hd, map_add, map_mul, map_mul, (hρ x).2 hx, zero_mul, add_zero]
  let w : Fin h → Fin N → ResidueField (Localization.AtPrime Q) := fun j i => ρ (d i (g j))
  have hw : LinearIndependent (ResidueField (Localization.AtPrime Q)) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    choose γ hγ using fun j => IsLocalRing.residue_surjective (c j)
    obtain ⟨⟨s0, hs0⟩, hint⟩ := IsLocalization.exist_integer_multiples (S := Localization.AtPrime Q)
      Q.primeCompl Finset.univ γ
    choose c' hc' using fun j => hint j (Finset.mem_univ j)
    have hρc : ∀ j, ρ (c' j) = ρ s0 * c j := by
      intro j
      simp only [ρ, RingHom.comp_apply, hc' j, Algebra.smul_def, map_mul, hγ j]
    have hxQ : ∑ j, c' j * g j ∈ Q := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hg j)
    have hDx : ∀ i, ρ (d i (∑ j, c' j * g j)) = 0 := by
      intro i
      have h0 := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at h0
      rw [map_sum, map_sum]
      calc ∑ j, ρ (d i (c' j * g j)) = ∑ j, ρ s0 * (c j * ρ (d i (g j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hDQ (g j) (hg j) (c' j) i, hρc j, mul_assoc]
        _ = ρ s0 * ∑ j, c j * ρ (d i (g j)) := by rw [Finset.mul_sum]
        _ = 0 := by rw [h0, mul_zero]
    have hxm : algebraMap S (Localization.AtPrime Q) (∑ j, c' j * g j) ∈
        Ideal.span (Set.range fun l => algebraMap S (Localization.AtPrime Q) (G l)) := by
      rw [← hspan]
      exact Ideal.mem_map_of_mem _ hxQ
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun (Localization.AtPrime Q)).mp hxm
    obtain ⟨⟨t, ht⟩, hint2⟩ := IsLocalization.exist_integer_multiples
      (S := Localization.AtPrime Q) Q.primeCompl Finset.univ β
    choose β' hβ' using fun l => hint2 l (Finset.mem_univ l)
    have heq : algebraMap S (Localization.AtPrime Q) (t * ∑ j, c' j * g j) =
        algebraMap S (Localization.AtPrime Q) (∑ l, β' l * G l) := by
      rw [map_mul, ← hβ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hβ' l]
      simp only [smul_eq_mul, Algebra.smul_def]
      ring
    obtain ⟨⟨u, hu⟩, hu'⟩ := (IsLocalization.eq_iff_exists Q.primeCompl
      (Localization.AtPrime Q)).mp heq
    simp only at hu'
    have hβQ : ∀ l, β' l ∈ Q := by
      let v : Fin N → ResidueField (Localization.AtPrime Q) := fun l => ρ (u * β' l)
      have hv : (ρ.mapMatrix (Matrix.of fun i l => d i (G l))).mulVec v = 0 := by
        ext i
        have h1 : ρ (d i (u * (t * ∑ j, c' j * g j))) = 0 := by
          rw [← mul_assoc, hDQ _ hxQ, hDx i, mul_zero]
        rw [hu', Finset.mul_sum, map_sum, map_sum] at h1
        rw [Pi.zero_apply, ← h1, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, hDQ (G l) (hG l), RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.of_apply, mul_comm]
      have hdet' : (ρ.mapMatrix (Matrix.of fun i l => d i (G l))).det ≠ 0 := by
        rw [← RingHom.map_det]
        exact fun h0 => hdet ((hρ _).1 h0)
      have hv0 : v = 0 := by
        by_contra hne
        exact hdet' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)
      intro l
      have h2 : u * β' l ∈ Q := (hρ _).1 (congrFun hv0 l)
      rcases Ideal.IsPrime.mem_or_mem inferInstance h2 with h3 | h3
      · exact absurd h3 hu
      · exact h3
    have hx2 : algebraMap S (Localization.AtPrime Q) (∑ j, c' j * g j) ∈
        maximalIdeal (Localization.AtPrime Q) ^ 2 := by
      have h1 : u * t * ∑ j, c' j * g j ∈ Q ^ 2 := by
        rw [mul_assoc, hu', Finset.mul_sum]
        refine Ideal.sum_mem _ fun l _ => ?_
        rw [pow_two, ← mul_assoc]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hβQ l)) (hG l)
      have h2 : algebraMap S (Localization.AtPrime Q) (u * t * ∑ j, c' j * g j) ∈
          maximalIdeal (Localization.AtPrime Q) ^ 2 := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ h1
      have hut : IsUnit (algebraMap S (Localization.AtPrime Q) (u * t)) :=
        IsLocalization.map_units (Localization.AtPrime Q)
          (⟨u * t, Q.primeCompl.mul_mem hu ht⟩ : Q.primeCompl)
      rw [map_mul] at h2
      have h3 := Ideal.mul_mem_left _ (↑hut.unit⁻¹) h2
      rwa [← mul_assoc, hut.val_inv_mul, one_mul] at h3
    have h4 := hind (fun j => algebraMap S (Localization.AtPrime Q) (c' j))
      (by simpa only [map_sum, map_mul] using hx2) j
    have h5 : ρ (c' j) = 0 := by
      simp only [ρ, RingHom.comp_apply, residue_eq_zero_iff]
      exact h4
    rw [hρc j] at h5
    have hs0' : ρ s0 ≠ 0 := fun h0 => hs0 ((hρ s0).1 h0)
    exact (mul_eq_zero.mp h5).resolve_left hs0'
  obtain ⟨e, he⟩ := CharZero.jacobianZero_exists_minor w hw
  refine ⟨e, fun hdetQ => he ?_⟩
  have hM : (Matrix.of fun i j => w j (e i)) =
      ρ.mapMatrix (Matrix.of fun i j => d (e i) (g j)) := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact (hρ _).2 hdetQ

private theorem excellentPowerSeries_regular_away {S B : Type u} [CommRing S] [IsRegularRing S]
    [CommRing B] (f : S →+* B) (hf : Function.Surjective f) (q : Ideal B) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q))
    (hWJ : ∃ (N : ℕ) (G : Fin N → S) (d : Fin N → S →+ S),
      (∀ i a b, d i (a * b) = a * d i b + b * d i a) ∧ (∀ l, G l ∈ q.comap f) ∧
      (q.comap f).map (algebraMap S (Localization.AtPrime (q.comap f))) =
        Ideal.span (Set.range fun l => algebraMap S (Localization.AtPrime (q.comap f)) (G l)) ∧
      (Matrix.of fun i l => d i (G l)).det ∉ q.comap f) :
    ∃ b ∉ q, ∀ (q' : Ideal B) [q'.IsPrime], b ∉ q' →
      IsRegularLocalRing (Localization.AtPrime q') := by
  classical
  obtain ⟨N, G, d₀, hd₀, hG, hGspan, hGdet⟩ := hWJ
  have hloc : ∀ (y : Ideal B) [y.IsPrime],
      IsRegularLocalRing (Localization.AtPrime (y.comap f) ⧸
        (RingHom.ker f).map (algebraMap S (Localization.AtPrime (y.comap f))))
        ↔ IsRegularLocalRing (Localization.AtPrime y) := by
    intro y _
    obtain ⟨e, -⟩ := formalFibreTransfer_equiv f hf y (RingHom.ker f) le_rfl
    have hIf : ((RingHom.ker f).map f).map (algebraMap B (Localization.AtPrime y)) = ⊥ := by
      rw [(Ideal.map_eq_bot_iff_le_ker f).mpr le_rfl, Ideal.map_bot]
    let e' := (e.trans (Ideal.quotEquivOfEq hIf)).trans (RingEquiv.quotientBot _)
    exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e', fun h => IsRegularLocalRing.of_ringEquiv e'.symm⟩
  have hIQ : ∀ (y : Ideal B) [y.IsPrime], RingHom.ker f ≤ y.comap f := fun y _ z hz => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hz]; exact zero_mem _
  have hQreg := (hloc q).mpr hq
  obtain ⟨h, g', hg'I, hind', hspan'⟩ := CharZero.fieldExcellentRegular_generators
    (A := Localization.AtPrime (q.comap f))
    ((RingHom.ker f).map (algebraMap S (Localization.AtPrime (q.comap f))))
  choose x hx using fun j => (IsLocalization.mem_map_algebraMap_iff (q.comap f).primeCompl
    (Localization.AtPrime (q.comap f))).mp (hg'I j)
  let g : Fin h → S := fun j => ((x j).1 : S)
  have hgI : ∀ j, g j ∈ RingHom.ker f := fun j => (x j).1.2
  have hgQ : ∀ j, g j ∈ q.comap f := fun j => hIQ q (hgI j)
  have hu : ∀ j, IsUnit (algebraMap S (Localization.AtPrime (q.comap f))
      ((x j).2 : S)) := fun j => IsLocalization.map_units _ (x j).2
  have hind : ∀ a : Fin h → Localization.AtPrime (q.comap f),
      ∑ j, a j * algebraMap S (Localization.AtPrime (q.comap f)) (g j) ∈
        maximalIdeal (Localization.AtPrime (q.comap f)) ^ 2 →
        ∀ j, a j ∈ maximalIdeal (Localization.AtPrime (q.comap f)) := by
    intro a ha j
    have hsum : ∑ j, a j * algebraMap S (Localization.AtPrime (q.comap f)) (g j) =
        ∑ j, (a j * algebraMap S (Localization.AtPrime (q.comap f))
          ((x j).2 : S)) * g' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (algebraMap _ _ _) (g' j), hx j]
    rw [hsum] at ha
    have h1 := hind' _ ha j
    rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem h1 with h2 | h2
    · exact h2
    · exact absurd (hu j) ((IsLocalRing.mem_maximalIdeal _).mp h2)
  obtain ⟨e, he⟩ := excellentPowerSeries_exists_minor (q.comap f) G hG hGspan d₀ hd₀ hGdet g hgQ hind
  have hspanQ : (RingHom.ker f).map (algebraMap S (Localization.AtPrime (q.comap f))) =
      (Ideal.span (Set.range g)).map (algebraMap S (Localization.AtPrime (q.comap f))) := by
    apply le_antisymm
    · rw [← hspan', Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have : g' j = algebraMap S (Localization.AtPrime (q.comap f)) (g j) *
          ↑(hu j).unit⁻¹ := by
        rw [← hx j, mul_assoc, (hu j).mul_val_inv, mul_one]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
    · refine Ideal.map_mono ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hgI j
  have hone : ∀ l ∈ RingHom.ker f, ∃ s ∈ (q.comap f).primeCompl, s * l ∈ Ideal.span (Set.range g) := by
    intro l hl
    have h1 := Ideal.mem_map_of_mem (algebraMap S (Localization.AtPrime (q.comap f))) hl
    rw [hspanQ, IsLocalization.mem_map_algebraMap_iff (q.comap f).primeCompl] at h1
    obtain ⟨⟨⟨y, hy⟩, s⟩, hys⟩ := h1
    dsimp only at hys
    rw [← map_mul, IsLocalization.eq_iff_exists (q.comap f).primeCompl] at hys
    obtain ⟨c, hc⟩ := hys
    refine ⟨c * s, mul_mem c.2 s.2, ?_⟩
    have : (c : S) * s * l = c * y := by rw [← hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hy
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f)
  choose! sl hsl hslm using hone
  let T : S := ∏ l ∈ t, sl l
  have hT : T ∈ (q.comap f).primeCompl :=
    Submonoid.prod_mem _ fun l hl => hsl l (ht ▸ Ideal.subset_span hl)
  have hTI : ∀ z ∈ RingHom.ker f, T * z ∈ Ideal.span (Set.range g) := by
    intro z hz
    rw [← ht] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      have : T = sl w * ∏ l ∈ t.erase w, sl l := (Finset.mul_prod_erase t sl hw).symm
      rw [this, mul_comm (sl w), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hslm w (ht ▸ Ideal.subset_span hw))
    | zero => rw [mul_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul a u _ hu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu
  set Δ := (Matrix.of fun i j => d₀ (e i) (g j)).det with hΔ
  refine ⟨f (Δ * T), fun hb => ?_, fun q' _ hb => ?_⟩
  · rw [← Ideal.mem_comap] at hb
    rcases Ideal.IsPrime.mem_or_mem inferInstance hb with h1 | h1
    · exact he h1
    · exact hT h1
  rw [← Ideal.mem_comap] at hb
  have hΔ' : Δ ∉ q'.comap f := fun h1 => hb (Ideal.mul_mem_right _ _ h1)
  have hT' : T ∉ q'.comap f := fun h1 => hb (Ideal.mul_mem_left _ _ h1)
  have hgQ' : ∀ j, g j ∈ q'.comap f := fun j => hIQ q' (hgI j)
  let d : Fin h → S →+ S := fun i => d₀ (e i)
  have hdl : ∀ i a b, d i (a * b) = a * d i b + b * d i a := fun i a b => hd₀ (e i) a b
  have hind2 := regularQuotient_independent_of_derivation (q'.comap f) g hgQ' d hdl hΔ'
  have hxm : ∀ j, algebraMap S (Localization.AtPrime (q'.comap f)) (g j) ∈
      maximalIdeal (Localization.AtPrime (q'.comap f)) := fun j => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hgQ' j)
  have hreg := (regularQuotient_of_independent
    (fun j => algebraMap S (Localization.AtPrime (q'.comap f)) (g j))
    hxm hind2).1
  have hspan2 : Ideal.span (Set.range fun j =>
      algebraMap S (Localization.AtPrime (q'.comap f)) (g j)) =
      (RingHom.ker f).map (algebraMap S (Localization.AtPrime (q'.comap f))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem _ (hgI j)
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap]
      have hTu : IsUnit (algebraMap S (Localization.AtPrime (q'.comap f)) T) :=
        IsLocalization.map_units _ (⟨T, hT'⟩ : (q'.comap f).primeCompl)
      have h1 : algebraMap S (Localization.AtPrime (q'.comap f)) z =
          ↑hTu.unit⁻¹ * algebraMap S (Localization.AtPrime (q'.comap f)) (T * z) := by
        rw [map_mul, ← mul_assoc, hTu.val_inv_mul, one_mul]
      rw [h1]
      refine Ideal.mul_mem_left _ _ ?_
      have h2 := Ideal.mem_map_of_mem (algebraMap S
        (Localization.AtPrime (q'.comap f))) (hTI z hz)
      rwa [Ideal.map_span, ← Set.range_comp] at h2
  rw [hspan2] at hreg
  exact (hloc q').mp hreg

section PowerSeries

variable (k : Type u) [Field k] (n : ℕ)

theorem excellentPowerSeries_isNoetherianRing : IsNoetherianRing (MvPowerSeries (Fin n) k) :=
  have := mvPowerSeries_isRegularRing (k := k) (Fin n)
  inferInstance

theorem excellentPowerSeries_isGRing : IsGRing (MvPowerSeries (Fin n) k) :=
  have := excellentPowerSeries_isNoetherianRing k n
  excellentPowerSeries_isGRing_of_isAdicComplete _

theorem excellentPowerSeries_isUniversallyCatenaryRing :
    IsUniversallyCatenaryRing (MvPowerSeries (Fin n) k) :=
  have := excellentPowerSeries_isNoetherianRing k n
  Mixed.completeCatenary_isUniversallyCatenaryRing _

theorem excellentPowerSeries_isExcellentRing_of_isJTwoRing
    (hJ : IsJTwoRing (MvPowerSeries (Fin n) k)) : IsExcellentRing (MvPowerSeries (Fin n) k) :=
  have := excellentPowerSeries_isNoetherianRing k n
  excellentPowerSeries_isExcellentRing_of_complete_of_isJTwoRing _ hJ

private theorem excellentPowerSeries_jacobian (m : ℕ)
    (Q : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) k))) [Q.IsPrime] :
    ∃ (N : ℕ) (G : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) k))
      (d : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) k) →+
        MvPolynomial (Fin m) (MvPowerSeries (Fin n) k)),
      (∀ i a b, d i (a * b) = a * d i b + b * d i a) ∧ (∀ l, G l ∈ Q) ∧
      Q.map (algebraMap _ (Localization.AtPrime Q)) =
        Ideal.span (Set.range fun l => algebraMap _ (Localization.AtPrime Q) (G l)) ∧
      (Matrix.of fun i l => d i (G l)).det ∉ Q := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    have : CharP k (ringChar k) := ringChar.charP k
    obtain ⟨h, G, d, -, hG, hspan, hdet⟩ := Excellent.jacobianSeries_exists (p := ringChar k) n m Q
    refine ⟨h, G, fun i => (d i).toLinearMap.toAddMonoidHom, fun i a b => ?_, hG, hspan, hdet⟩
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  · have : CharZero k := by
      have h' := ringChar.charP k
      rw [hp] at h'
      exact CharP.charP_to_charZero k
    have : IsRegularRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) k)) :=
      Mixed.completeCatenary_isRegularRing_mvPolynomial_field k n m
    obtain ⟨N, G, d, hl, hG, hdet, hht⟩ := Mixed.fibreCharZero_jacobian n m Q
    exact ⟨N, G, d, hl, hG, Mixed.fibreCharZero_span_of_det Q G hG d hl hdet hht, hdet⟩

theorem excellentPowerSeries_isJTwoRing : IsJTwoRing (MvPowerSeries (Fin n) k) := by
  intro B _ _ _
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (MvPowerSeries (Fin n) k) B)
  have : IsRegularRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) k)) :=
    Mixed.completeCatenary_isRegularRing_mvPolynomial_field k n m
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨b, hbz, hb⟩ := excellentPowerSeries_regular_away f.toRingHom hf z.asIdeal hz
    (excellentPowerSeries_jacobian k n m (z.asIdeal.comap f.toRingHom))
  exact ⟨PrimeSpectrum.basicOpen b, fun y hy => hb y.asIdeal hy, PrimeSpectrum.isOpen_basicOpen,
    hbz⟩

theorem excellentPowerSeries_isExcellentRing : IsExcellentRing (MvPowerSeries (Fin n) k) :=
  excellentPowerSeries_isExcellentRing_of_isJTwoRing k n (excellentPowerSeries_isJTwoRing k n)

end PowerSeries

end LargeCharacteristic

end
