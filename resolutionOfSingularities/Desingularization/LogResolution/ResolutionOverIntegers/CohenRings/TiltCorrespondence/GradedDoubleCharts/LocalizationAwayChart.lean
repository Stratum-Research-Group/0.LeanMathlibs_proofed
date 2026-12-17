import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedPolynomialChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison MvPolynomial
universe u

namespace AdicIdealPolynomial

theorem exists_span_pow_le_span {p : ℕ} {U : Type u} [CommRing U] (FF x g : U) (hFF : (p : U) = FF + x * g) (m : ℕ) :
    ∃ N, Ideal.span {(p : U), x} ^ N ≤ Ideal.span {FF, x ^ m} := by
  classical
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.toFinite _))
  rw [Ideal.span_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · refine ⟨m, ?_⟩
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (FF + x * g) (x * g) m
    have e : (p : U) ^ m = FF * c + x ^ m * g ^ m := by
      rw [hFF]; linear_combination hc
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · exact ⟨m, Ideal.subset_span (by simp)⟩

section
variable {p n e : ℕ} {S T T' : Type u} [CommRing S] [CommRing T] [CommRing T']

theorem adicIdealPolynomial_eq_span (C : StrictLogChart p n S) (e : ℕ) :
    adicIdealPolynomial C e = Ideal.span {(p : MvPolynomial (Fin e) S), MvPolynomial.C C.monomial} := by
  rw [adicIdealPolynomial, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]

theorem exists_pow_mul_mem_span_of_map_mem_span {C : StrictLogChart p n S} {ιP : MvPolynomial (Fin e) S →+* T} (hP : IsCompletedPolynomialRing C e T ιP)
    {n₀ : ℕ} {C₀ : StrictLogChart p n₀ T} (h0x : C₀.monomial = ιP (MvPolynomial.C C.monomial)) {F : MvPolynomial (Fin e) S} {ιL : T →+* T'}
    (hL : IsCompletedLocalization C₀ (ιP F) T' ιL) (a b : MvPolynomial (Fin e) S) (N : ℕ) (hN : adicIdealPolynomial C e ^ N ≤ Ideal.span {a, b})
    (f : MvPolynomial (Fin e) S) (hf : ιL (ιP f) ∈ Ideal.span {ιL (ιP a), ιL (ιP b)}) :
    ∃ i, F ^ i * f ∈ Ideal.span {a, b} := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hf
  have hcT : adicIdeal C₀ ιL = (AdicCompletePBasis.adicIdeal C ιP).map ιL := by
    rw [adicIdeal, AdicCompletePBasis.adicIdeal, Ideal.map_span, Set.image_pair, map_natCast, h0x]
  have hcc : C₀.completionIdeal = AdicCompletePBasis.adicIdeal C ιP := by rw [StrictLogChart.completionIdeal, h0x]
  have approx : ∀ w : T', ∃ (w0 : MvPolynomial (Fin e) S) (k : ℕ), w * ιL (ιP F) ^ k - ιL (ιP w0) ∈ adicIdeal C₀ ιL ^ N := by
    intro w
    obtain ⟨s, k, hs⟩ := hL.surj N w
    obtain ⟨w0, hw0⟩ := hP.surj N s
    refine ⟨w0, k, ?_⟩
    have h2 : ιL (s - ιP w0) ∈ adicIdeal C₀ ιL ^ N := by
      rw [hcT, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ιL hw0
    have e : w * ιL (ιP F) ^ k - ιL (ιP w0) = (w * ιL (ιP F) ^ k - ιL s) + ιL (s - ιP w0) := by
      rw [map_sub]; ring
    rw [e]; exact Ideal.add_mem _ hs h2
  obtain ⟨u0, ku, hu⟩ := approx u
  obtain ⟨v0, kv, hv⟩ := approx v
  have key : ιL (ιP (F ^ (ku + kv) * f - (F ^ kv * u0 * a + F ^ ku * v0 * b))) ∈ adicIdeal C₀ ιL ^ N := by
    have e : ιL (ιP (F ^ (ku + kv) * f - (F ^ kv * u0 * a + F ^ ku * v0 * b))) =
        ιL (ιP F) ^ kv * ιL (ιP a) * (u * ιL (ιP F) ^ ku - ιL (ιP u0)) +
        ιL (ιP F) ^ ku * ιL (ιP b) * (v * ιL (ιP F) ^ kv - ιL (ιP v0)) := by
      simp only [map_sub, map_add, map_mul, map_pow]
      rw [← huv]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv)
  obtain ⟨i, hi⟩ := hL.inj N _ key
  rw [hcc, ← map_pow, ← map_mul] at hi
  have h3 := hN (hP.inj N _ hi)
  refine ⟨i + (ku + kv), ?_⟩
  have e : F ^ (i + (ku + kv)) * f = F ^ i * (F ^ (ku + kv) * f - (F ^ kv * u0 * a + F ^ ku * v0 * b)) +
      F ^ i * (F ^ kv * u0 * a + F ^ ku * v0 * b) := by ring
  rw [e]
  exact Ideal.add_mem _ h3 (Ideal.mul_mem_left _ _ (Ideal.mem_span_pair.mpr ⟨F ^ kv * u0, F ^ ku * v0, rfl⟩))

end

end AdicIdealPolynomial

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension.AdicIdealPolynomial

theorem exists_chartOfAffine_localizationAway_mvPolynomial {p n : ℕ} {S R T T' : Type u} [CommRing S] [CommRing R] [CommRing T] [CommRing T']
    (C : StrictLogChart p n S) (πR : R) (fch : ChartOfAffine C R (Ideal.span {πR}))
    (hπ : fch.ι πR = Ideal.Quotient.mk _ C.monomial) (hs : S) (hR : R) (hh : fch.ι hR = Ideal.Quotient.mk _ hs)
    (e₁ e₂ : ℕ) (ιP : MvPolynomial (Fin (e₁ + e₂)) S →+* T) (hP : IsCompletedPolynomialRing C (e₁ + e₂) T ιP)
    {n₀ : ℕ} (C₀ : StrictLogChart p n₀ T) (h0x : C₀.monomial = ιP (MvPolynomial.C C.monomial)) (ιL : T →+* T')
    (hL : IsCompletedLocalization C₀ (ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) T' ιL)
    {n' : ℕ} (C' : StrictLogChart p n' T') (h'x : C'.monomial = ιL (ιP (MvPolynomial.C C.monomial)))
    (h'F : C'.definingEquation p = ιL (ιP (MvPolynomial.C (C.definingEquation p)))) :
    ∃ fch' : ChartOfAffine C' (Localization.Away
        (MvPolynomial.C hR * ∏ k : Fin e₁, X (Fin.castAdd e₂ k) : MvPolynomial (Fin (e₁ + e₂)) R))
        (Ideal.span {algebraMap _ _ (MvPolynomial.C πR : MvPolynomial (Fin (e₁ + e₂)) R)}),
      (∀ (r : R) (s : S), fch.ι r = Ideal.Quotient.mk _ s →
        fch'.ι (algebraMap _ _ (MvPolynomial.C r : MvPolynomial (Fin (e₁ + e₂)) R)) =
          Ideal.Quotient.mk _ (ιL (ιP (MvPolynomial.C s)))) ∧
      ∀ k, fch'.ι (algebraMap _ _ (X k : MvPolynomial (Fin (e₁ + e₂)) R)) = Ideal.Quotient.mk _ (ιL (ιP (X k))) := by
  classical
  set F : MvPolynomial (Fin (e₁ + e₂)) S := MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k) with hFdef
  set fR : MvPolynomial (Fin (e₁ + e₂)) R := MvPolynomial.C hR * ∏ k : Fin e₁, X (Fin.castAdd e₂ k) with hfRdef
  set Ψ : MvPolynomial (Fin (e₁ + e₂)) S →+* T' := ιL.comp ιP with hΨ
  have hle : (Ideal.span {C.definingEquation p}) ≤ (Ideal.span {C'.definingEquation p}).comap (Ψ.comp MvPolynomial.C) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show Ψ (MvPolynomial.C (C.definingEquation p)) ∈ (Ideal.span {C'.definingEquation p})
    rw [hΨ, RingHom.comp_apply, ← h'F]; exact Ideal.mem_span_singleton_self _
  set qm : S ⧸ (Ideal.span {C.definingEquation p}) →+* T' ⧸ (Ideal.span {C'.definingEquation p}) :=
    Ideal.quotientMap (Ideal.span {C'.definingEquation p}) (Ψ.comp MvPolynomial.C) hle
  set E : MvPolynomial (Fin (e₁ + e₂)) (S ⧸ (Ideal.span {C.definingEquation p})) →+* T' ⧸ (Ideal.span {C'.definingEquation p}) :=
    eval₂Hom qm (fun k => Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ (X k)))
  set ι0 : MvPolynomial (Fin (e₁ + e₂)) R →+* T' ⧸ (Ideal.span {C'.definingEquation p}) := E.comp (MvPolynomial.map fch.ι)
  have hE : E.comp (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))) =
      (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p})).comp Ψ := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [E, qm, RingHom.comp_apply, map_C, eval₂Hom_C, Ideal.quotientMap_mk]
    · intro k
      simp only [E, RingHom.comp_apply, map_X, eval₂Hom_X']
  have hlift : ∀ (a : MvPolynomial (Fin (e₁ + e₂)) R) (f : MvPolynomial (Fin (e₁ + e₂)) S),
      MvPolynomial.map fch.ι a = MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) f →
        ι0 a = Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ f) := by
    intro a f h
    show E (MvPolynomial.map fch.ι a) = _
    rw [h]; exact RingHom.congr_fun hE f
  have hF : MvPolynomial.map fch.ι fR = MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) F := by
    simp only [fR, F, map_mul, map_C, map_prod, map_X, hh]
  obtain ⟨V, hV⟩ := hL.unit.exists_right_inv
  have hHV : Ψ F * V = 1 := hV
  have hunit : IsUnit (ι0 fR) := by
    rw [hlift _ _ hF]; exact (hL.unit).map (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}))
  let ι' := IsLocalization.Away.lift (S := Localization.Away fR) fR hunit
  have hι' : ∀ a, ι' (algebraMap _ _ a) = ι0 a := IsLocalization.Away.lift_eq fR hunit
  have hpP : ((p : ℕ) : MvPolynomial (Fin (e₁ + e₂)) S) =
      MvPolynomial.C (C.definingEquation p) + MvPolynomial.C C.monomial * MvPolynomial.C C.g := by
    rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]; ring
  have hIS : ∀ m : ℕ, Ideal.span {MvPolynomial.C (C.definingEquation p), (MvPolynomial.C C.monomial) ^ m} =
      (Ideal.span {C.definingEquation p, C.monomial ^ m}).map (MvPolynomial.C : S →+* MvPolynomial (Fin (e₁ + e₂)) S) := by
    intro m; rw [Ideal.map_span, Set.image_pair, map_pow]
  have hΨx : ∀ m : ℕ, Ψ (MvPolynomial.C C.monomial ^ m) = C'.monomial ^ m := by
    intro m; rw [map_pow, h'x]; rfl
  have hmkQ : ∀ w : T', Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (C'.definingEquation p * w) = 0 := fun w =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  refine ⟨⟨ι', ?_, fun m => ⟨?_, ?_⟩⟩, fun r s hrs => ?_, fun k => ?_⟩
  · rw [Ideal.map_span, Set.image_singleton, hι']
    congr 1
    rw [hlift (MvPolynomial.C πR) (MvPolynomial.C C.monomial) (by simp only [map_C, hπ]), hΨ, RingHom.comp_apply, ← h'x]
  · intro s
    obtain ⟨N, hN⟩ := exists_span_pow_le_span _ _ _ hpP m
    rw [← adicIdealPolynomial_eq_span] at hN
    have hc : (adicIdealPolynomial C (e₁ + e₂)).map Ψ = adicIdeal C₀ ιL := by
      rw [adicIdealPolynomial_eq_span, Ideal.map_span, Set.image_pair, map_natCast, adicIdeal, h0x]; rfl
    have hJ : (Ideal.span {MvPolynomial.C (C.definingEquation p), MvPolynomial.C C.monomial ^ m}).map Ψ =
        Ideal.span {C'.definingEquation p, C'.monomial ^ m} := by
      rw [Ideal.map_span, Set.image_pair, hΨx, h'F]; rfl
    have hN' : adicIdeal C₀ ιL ^ N ≤ Ideal.span {C'.definingEquation p, C'.monomial ^ m} := by
      rw [← hc, ← hJ, ← Ideal.map_pow]; exact Ideal.map_mono hN
    obtain ⟨y0, k, hy0⟩ := hL.surj N s
    obtain ⟨f, hf⟩ := hP.surj N y0
    have h1 : s * Ψ F ^ k - Ψ f ∈ Ideal.span {C'.definingEquation p, C'.monomial ^ m} := by
      refine hN' ?_
      have h2 : ιL (y0 - ιP f) ∈ adicIdeal C₀ ιL ^ N := by
        have hcT : adicIdeal C₀ ιL = (AdicCompletePBasis.adicIdeal C ιP).map ιL := by
          rw [adicIdeal, AdicCompletePBasis.adicIdeal, Ideal.map_span, Set.image_pair, map_natCast, h0x]
        rw [hcT, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ιL hf
      have e : s * Ψ F ^ k - Ψ f = (s * ιL (ιP F) ^ k - ιL y0) + ιL (y0 - ιP f) := by
        simp only [hΨ, RingHom.comp_apply, map_sub]; ring
      rw [e]; exact Ideal.add_mem _ hy0 h2
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h1
    have happ : ∀ f : MvPolynomial (Fin (e₁ + e₂)) S, ∃ (a : MvPolynomial (Fin (e₁ + e₂)) R)
        (g : MvPolynomial (Fin (e₁ + e₂)) S),
        MvPolynomial.map fch.ι a =
          MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) (f - MvPolynomial.C C.monomial ^ m * g) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C s0 =>
        obtain ⟨r, y, hry⟩ := (fch.modπ m).1 s0
        refine ⟨MvPolynomial.C r, MvPolynomial.C y, ?_⟩
        have hry' : fch.ι r = Ideal.Quotient.mk _ s0 - Ideal.Quotient.mk _ (C.monomial ^ m * y) := by
          rw [← hry]; ring
        simp only [map_C, map_sub, map_mul, map_pow, hry']
      | add f1 f2 h1 h2 =>
        obtain ⟨a1, g1, h1⟩ := h1
        obtain ⟨a2, g2, h2⟩ := h2
        refine ⟨a1 + a2, g1 + g2, ?_⟩
        rw [map_add, h1, h2, ← map_add]; congr 1; ring
      | mul_X f0 k0 h0 =>
        obtain ⟨a0, g0, h0⟩ := h0
        refine ⟨a0 * X k0, g0 * X k0, ?_⟩
        rw [map_mul, h0, map_X, ← map_X (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) k0, ← map_mul]; congr 1; ring
    obtain ⟨a, g, hag⟩ := happ f
    have hι0a : ι0 a = Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ f) -
        Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (C'.monomial ^ m * Ψ g) := by
      rw [hlift a _ hag, map_sub, map_sub, map_mul, hΨx]
    set w := IsLocalization.Away.invSelf (S := Localization.Away fR) fR
    have hw : algebraMap _ (Localization.Away fR) fR * w = 1 := IsLocalization.Away.mul_invSelf fR
    refine ⟨algebraMap _ _ a * w ^ k, (d + Ψ g) * V ^ k, ?_⟩
    have hι'w : ι' w * ι0 fR = 1 := by rw [← hι', ← map_mul, mul_comm, hw, map_one]
    have hfRΨ : ι0 fR = Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ F) := hlift _ _ hF
    have hV' : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ F) ^ k *
        Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k = 1 := by
      rw [← mul_pow, ← map_mul, hHV, map_one, one_pow]
    have hsF : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (s * Ψ F ^ k) =
        Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ f) +
          Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (C'.monomial ^ m * d) := by
      have := congrArg (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p})) hcd
      rw [map_add, mul_comm c, hmkQ, zero_add, mul_comm d] at this
      rw [this, ← map_add]; congr 1; ring
    rw [map_mul, map_pow, hι']
    have hw' : ι' w = ι' w * (ι0 fR * ι' w) := by rw [mul_comm (ι0 fR), hι'w, mul_one]
    calc Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) s - ι0 a * ι' w ^ k
        = (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (s * Ψ F ^ k) - ι0 a) * (ι' w) ^ k *
            (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ F) ^ k *
              Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k) := by
          rw [hV', mul_one, map_mul, map_pow, sub_mul, mul_assoc, ← mul_pow, ← hfRΨ, mul_comm (ι0 fR), hι'w,
            one_pow, mul_one]
      _ = (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (s * Ψ F ^ k) - ι0 a) *
            Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) V ^ k * (ι0 fR * ι' w) ^ k := by
          rw [← hfRΨ]; ring
      _ = _ := by
          rw [mul_comm (ι0 fR), hι'w, one_pow, mul_one, hsF, hι0a]
          simp only [map_mul, map_add, map_pow]; ring
  · intro r hr
    obtain ⟨y, hy⟩ := hr
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers fR) r
    simp only at hak
    obtain ⟨f, hf⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective (MvPolynomial.map fch.ι a)
    have hfR0 : ι0 fR = Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ F) := hlift _ _ hF
    have h1 : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (Ψ f) =
        Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (C'.monomial ^ m * (y * Ψ F ^ k)) := by
      rw [← hlift a f hf.symm, ← hι', ← hak, map_mul, hy, hι', map_pow, hfR0]
      simp only [map_mul, map_pow]; ring
    rw [Ideal.Quotient.eq] at h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨N, hN⟩ := exists_span_pow_le_span _ _ _ hpP m
    rw [← adicIdealPolynomial_eq_span] at hN
    have hmem : ιL (ιP f) ∈
        Ideal.span {ιL (ιP (MvPolynomial.C (C.definingEquation p))), ιL (ιP (MvPolynomial.C C.monomial ^ m))} := by
      refine Ideal.mem_span_pair.mpr ⟨c, y * Ψ F ^ k, ?_⟩
      have e1 : ιL (ιP (MvPolynomial.C (C.definingEquation p))) = C'.definingEquation p := h'F.symm
      have e2 : ιL (ιP (MvPolynomial.C C.monomial ^ m)) = C'.monomial ^ m := hΨx m
      rw [e1, e2]
      show _ = Ψ f
      linear_combination hc
    obtain ⟨i, hi⟩ := exists_pow_mul_mem_span_of_map_mem_span hP h0x hL _ _ N hN f hmem
    rw [hIS, MvPolynomial.mem_map_C_iff] at hi
    have hai : MvPolynomial.map fch.ι (fR ^ i * a) =
        MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) (F ^ i * f) := by
      rw [map_mul, map_mul, map_pow, map_pow, hF, hf]
    have hcoef : ∀ μ, (fR ^ i * a).coeff μ ∈ Ideal.span {πR} ^ m := by
      intro μ
      have hμ := congrArg (MvPolynomial.coeff μ) hai
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hμ
      obtain ⟨c1, d1, hcd1⟩ := Ideal.mem_span_pair.mp (hi μ)
      refine (fch.modπ m).2 _ ⟨d1, ?_⟩
      rw [hμ, ← hcd1, map_add, mul_comm c1, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), zero_add, mul_comm]
    have h2 : fR ^ i * a ∈
        (Ideal.span {πR} ^ m).map (MvPolynomial.C : R →+* MvPolynomial (Fin (e₁ + e₂)) R) :=
      MvPolynomial.mem_map_C_iff.mpr hcoef
    have h3 := Ideal.mem_map_of_mem (algebraMap _ (Localization.Away fR)) h2
    rw [Ideal.map_map, Ideal.map_pow, Ideal.map_span, Set.image_singleton] at h3
    have e : algebraMap _ (Localization.Away fR) (fR ^ i * a) = (algebraMap _ _ fR) ^ (i + k) * r := by
      rw [map_mul, ← hak, map_pow, map_pow, pow_add]; ring
    rw [e] at h3
    exact CompletedChartLocalization.mem_of_isUnit_mul ((IsLocalization.Away.algebraMap_isUnit fR).pow _) h3
  · show ι' _ = _
    rw [hι', hlift (MvPolynomial.C r) (MvPolynomial.C s) (by simp only [map_C, hrs])]; rfl
  · show ι' _ = _
    rw [hι']
    show E (MvPolynomial.map fch.ι (X k)) = _
    rw [map_X, eval₂Hom_X']; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
