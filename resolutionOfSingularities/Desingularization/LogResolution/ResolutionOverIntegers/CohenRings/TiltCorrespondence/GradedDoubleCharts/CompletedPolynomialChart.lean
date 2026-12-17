import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedPolynomialRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RestrictedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis MvPolynomial
universe u

namespace AdicCompletePBasis

variable {p n e : ℕ} {S T : Type u} [CommRing S] [CommRing T] {C : StrictLogChart p n S}
  {ι : MvPolynomial (Fin e) S →+* T}

noncomputable abbrev adicIdeal (C : StrictLogChart p n S) (ι : MvPolynomial (Fin e) S →+* T) : Ideal T :=
  Ideal.span {(p : T), ι (MvPolynomial.C C.monomial)}

noncomputable abbrev coordinates (C : StrictLogChart p n S) (e : ℕ) : Fin (n + e) → MvPolynomial (Fin e) S :=
  Fin.append (fun i => (MvPolynomial.C (C.coord i) : MvPolynomial (Fin e) S)) (fun k => X k)

theorem adicIdeal_eq_map_adicIdealPolynomial : adicIdeal C ι = (adicIdealPolynomial C e).map ι := by
  rw [adicIdealPolynomial, Ideal.map_map, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  rfl

theorem apply_mem_adicIdeal_pow_of_mem_pow {m : ℕ} {f : MvPolynomial (Fin e) S} (hf : f ∈ adicIdealPolynomial C e ^ m) : ι f ∈ adicIdeal C ι ^ m := by
  have := Ideal.mem_map_of_mem ι hf
  rwa [Ideal.map_pow, ← adicIdeal_eq_map_adicIdealPolynomial] at this

theorem mem_of_forall_mem_sup_adicIdeal_pow (hC : IsCompletedPolynomialRing C e T ι) [IsNoetherianRing T] (J : Ideal T) (a : T)
    (ha : ∀ m : ℕ, a ∈ J ⊔ adicIdeal C ι ^ m) : a ∈ J := by
  have := hC.complete
  have hjac := IsAdicComplete.le_jacobson (adicIdeal C ι)
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := T ⧸ J) (adicIdeal C ι) hjac
  have hmem : (Ideal.Quotient.mk J a : T ⧸ J) ∈ (⨅ i : ℕ, adicIdeal C ι ^ i • ⊤ : Submodule T (T ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨j, hj, b, hb, hjb⟩ := Submodule.mem_sup.mp (ha i)
    have e : Ideal.Quotient.mk J a = b • (1 : T ⧸ J) := by
      rw [← hjb, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
    rw [e]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

variable [hp : Fact p.Prime]

theorem eq_zero_of_p_mul_eq_zero (hC : IsCompletedPolynomialRing C e T ι) [IsNoetherianRing T] (c : T) (hc : (p : T) * c = 0) : c = 0 := by
  have := C.noeth
  have hS : IsSMulRegular (MvPolynomial (Fin e) S) ((p : ℕ) : MvPolynomial (Fin e) S) :=
    PBasisPair.isSMulRegular_natCast_mvPolynomial C.fpair.1
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (adicIdealPolynomial C e)
    (Ideal.span {((p : ℕ) : MvPolynomial (Fin e) S)} : Submodule (MvPolynomial (Fin e) S) (MvPolynomial (Fin e) S))
  have key : ∀ m, c ∈ adicIdeal C ι ^ m := by
    intro m
    obtain ⟨s, hs⟩ := hC.surj (m + k) c
    have h1 : ι ((p : MvPolynomial (Fin e) S) * s) ∈ adicIdeal C ι ^ (m + k) := by
      have e : ι ((p : MvPolynomial (Fin e) S) * s) = -((p : T) * (c - ι s)) := by
        rw [map_mul, map_natCast]; linear_combination hc
      rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ hs)
    have hi := hC.inj _ _ h1
    have h2 : (p : MvPolynomial (Fin e) S) * s ∈ (adicIdealPolynomial C e ^ (m + k) • ⊤ ⊓
        Ideal.span {((p : ℕ) : MvPolynomial (Fin e) S)} : Submodule _ (MvPolynomial (Fin e) S)) := by
      refine ⟨?_, ?_⟩
      · show (p : MvPolynomial (Fin e) S) * s ∈ adicIdealPolynomial C e ^ (m + k) • (⊤ : Submodule _ (MvPolynomial (Fin e) S))
        rw [smul_eq_mul, Ideal.mul_top]; exact hi
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [hk (m + k) (by omega), Nat.add_sub_cancel] at h2
    have h3 : (p : MvPolynomial (Fin e) S) * s ∈ adicIdealPolynomial C e ^ m * Ideal.span {((p : ℕ) : MvPolynomial (Fin e) S)} := by
      have := Submodule.smul_mono (le_refl (adicIdealPolynomial C e ^ m))
        (inf_le_right : adicIdealPolynomial C e ^ k • ⊤ ⊓ Ideal.span {((p : ℕ) : MvPolynomial (Fin e) S)} ≤ _) h2
      rwa [smul_eq_mul] at this
    obtain ⟨u, hu, hup⟩ := Ideal.mem_mul_span_singleton.mp h3
    have hsu : s = u := by
      apply hS
      show (p : MvPolynomial (Fin e) S) * s = (p : MvPolynomial (Fin e) S) * u
      rw [mul_comm (p : MvPolynomial (Fin e) S) u, hup]
    have h4 : ι s ∈ adicIdeal C ι ^ m := by rw [hsu]; exact apply_mem_adicIdeal_pow_of_mem_pow hu
    have e : c = (c - ι s) + ι s := by ring
    rw [e]; exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) hs) h4
  have := mem_of_forall_mem_sup_adicIdeal_pow hC ⊥ c (fun m => Submodule.mem_sup_right (key m))
  exact (Submodule.mem_bot T).mp this

theorem isSMulRegular_p (hC : IsCompletedPolynomialRing C e T ι) [IsNoetherianRing T] : IsSMulRegular T (p : T) := by
  intro a b hab
  change (p : T) * a = (p : T) * b at hab
  have : (p : T) * (a - b) = 0 := by rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_p_mul_eq_zero hC _ this)

theorem span_p_le_adicIdeal : Ideal.span {(p : T)} ≤ adicIdeal C ι := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
  (Ideal.subset_span (by simp)))

theorem isAdicComplete_span_p (hC : IsCompletedPolynomialRing C e T ι) [IsNoetherianRing T] : IsAdicComplete (Ideal.span {(p : T)}) T := by
  have := hC.complete
  have hpow : ∀ n, Ideal.span {(p : T)} ^ n ≤ adicIdeal C ι ^ n := fun n => Ideal.pow_right_mono span_p_le_adicIdeal n
  have H : IsHausdorff (Ideal.span {(p : T)}) T := ⟨fun x hx => by
    have : x ∈ (⊥ : Ideal T) := mem_of_forall_mem_sup_adicIdeal_pow hC ⊥ x (fun m => Submodule.mem_sup_right (hpow m (by
      have := hx m; rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this)))
    exact (Submodule.mem_bot T).mp this⟩
  have P : IsPrecomplete (Ideal.span {(p : T)}) T := ⟨fun f hf => by
    have hf' : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (adicIdeal C ι ^ m • ⊤ : Submodule T T)] := by
      intro m n hmn
      have := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this ⊢
      exact hpow m this
    obtain ⟨L, hL'⟩ := IsPrecomplete.prec inferInstance hf'
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine mem_of_forall_mem_sup_adicIdeal_pow hC _ _ (fun M => ?_)
    have h1 := hf (le_max_left n M)
    have h2 := hL' (max n M)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1 h2
    have e : f n - L = (f n - f (max n M)) + (f (max n M) - L) := by ring
    rw [e]
    exact Submodule.add_mem_sup h1 (Ideal.pow_le_pow_right (le_max_right n M) h2)⟩
  exact {}

theorem isPBasis_mk_coordinates_mvPolynomial (C : StrictLogChart p n S) (e : ℕ) :
    NilpotentLifting.IsPBasis p (fun k => Ideal.Quotient.mk (Ideal.span {(p : MvPolynomial (Fin e) S)}) (coordinates C e k)) := by
  have hB : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)) := C.fpair.2.2
  have h0 : ((p : ℕ) : S ⧸ Ideal.span {(p : S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisPair.isPBasis_mvPolynomial_of_natCast_eq_zero (N := e) h0 hB
  have hI : (Ideal.span {(p : S)}).map (MvPolynomial.C : S →+* MvPolynomial (Fin e) S) =
      Ideal.span {(p : MvPolynomial (Fin e) S)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let eq := (quotientEquivQuotientMvPolynomial (σ := Fin e) (Ideal.span {(p : S)})).toRingEquiv.trans
    (Ideal.quotEquivOfEq hI)
  have h2 := FrobeniusIdealRefinement.isPBasis_map_localization hp.out.pos h1 eq.toRingHom 1 (by simp) (fun a' => ⟨eq.symm a', 0, by simp⟩)
    (fun a ha => ⟨0, by simpa using ha⟩)
  convert h2 using 2 with k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [eq, coordinates, quotientEquivQuotientMvPolynomial]
  · simp [eq, coordinates, quotientEquivQuotientMvPolynomial]

theorem isPBasis_mk_coordinates (hC : IsCompletedPolynomialRing C e T ι) [IsNoetherianRing T] :
    NilpotentLifting.IsPBasis p (fun k => Ideal.Quotient.mk (Ideal.span {(p : T)}) (ι (coordinates C e k))) := by
  have := C.noeth
  set KP : Ideal (MvPolynomial (Fin e) S) := Ideal.span {(p : MvPolynomial (Fin e) S)}
  set primeSpanIdeal : Ideal T := Ideal.span {(p : T)}
  have hle : KP ≤ primeSpanIdeal.comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ι (p : MvPolynomial (Fin e) S) ∈ primeSpanIdeal
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set f : MvPolynomial (Fin e) S ⧸ KP →+* T ⧸ primeSpanIdeal := Ideal.quotientMap primeSpanIdeal ι hle
  set J : Ideal (MvPolynomial (Fin e) S ⧸ KP) := (adicIdealPolynomial C e).map (Ideal.Quotient.mk KP)
  have hfg : J.FG := Ideal.FG.map (IsNoetherian.noetherian _) _
  have hJ : J.map f = (adicIdeal C ι).map (Ideal.Quotient.mk primeSpanIdeal) := by
    rw [Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map, ← adicIdeal_eq_map_adicIdealPolynomial]
  have hB : ((p : ℕ) : MvPolynomial (Fin e) S ⧸ KP) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk KP), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hB' : ((p : ℕ) : T ⧸ primeSpanIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk primeSpanIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hc : IsAdicComplete (J.map f) (T ⧸ primeSpanIdeal) := by
    rw [hJ]; exact FrobeniusIdealRefinement.isAdicComplete_map_quotient _ hC.complete primeSpanIdeal
  have hsurj : ∀ (m : ℕ) (b' : T ⧸ primeSpanIdeal), ∃ b, b' - f b ∈ J.map f ^ m := by
    intro m b'
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨g, hg⟩ := hC.surj m a
    refine ⟨Ideal.Quotient.mk KP g, ?_⟩
    rw [hJ, ← Ideal.map_pow, Ideal.quotientMap_mk, ← map_sub]
    exact Ideal.mem_map_of_mem _ hg
  have hinj : ∀ (m : ℕ) (b : MvPolynomial (Fin e) S ⧸ KP), f b ∈ J.map f ^ m → b ∈ J ^ m := by
    intro m b hb
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hJ, ← Ideal.map_pow, Ideal.quotientMap_mk, Ideal.mem_quotient_iff_mem_sup] at hb
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hb
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    obtain ⟨w0, hw0⟩ := hC.surj m w
    have h1 : ι (g - (p : MvPolynomial (Fin e) S) * w0) ∈ adicIdeal C ι ^ m := by
      have e : ι (g - (p : MvPolynomial (Fin e) S) * w0) = u + (p : T) * (w - ι w0) := by
        rw [map_sub, map_mul, map_natCast, ← huv]; ring
      rw [e]; exact Ideal.add_mem _ hu (Ideal.mul_mem_left _ _ hw0)
    have h2 := hC.inj m _ h1
    rw [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup]
    have e : g = (g - (p : MvPolynomial (Fin e) S) * w0) + (p : MvPolynomial (Fin e) S) * w0 := by ring
    rw [e]
    exact Submodule.add_mem_sup h2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have H := FrobeniusIdealRefinement.isPBasis_map_of_isAdicComplete hp.out hB hB' (isPBasis_mk_coordinates_mvPolynomial C e) f J hfg hc hsurj hinj
  convert H using 2 with k
  rw [Ideal.quotientMap_mk]

end AdicCompletePBasis

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension.AdicCompletePBasis

theorem existsChartOnCompletedPolynomial (p : ℕ) [hp : Fact p.Prime] : ExistsChartOnCompletedPolynomial.{u} p := by
  intro n e S T _ _ C ι hC hT
  let τ' : MvPolynomial (Fin (n + e)) ℤ →+* T := MvPolynomial.eval₂Hom (Int.castRingHom T) (fun l => ι (coordinates C e l))
  have hτ : ∀ l, τ' (MvPolynomial.X l) = ι (coordinates C e l) := fun l => MvPolynomial.eval₂Hom_X' _ _ _
  let α' : Fin (n + e) → ℕ := Fin.append C.α (fun _ => 0)
  have hx : ∏ l, τ' (MvPolynomial.X l) ^ α' l = ι (MvPolynomial.C C.monomial) := by
    rw [Fin.prod_univ_add]
    simp only [hτ, α', coordinates, Fin.append_left, Fin.append_right, pow_zero, Finset.prod_const_one, mul_one,
      StrictLogChart.monomial, map_prod, map_pow]
  have hfp : IsPBasisPair p (fun l => τ' (MvPolynomial.X l)) := by
    refine ⟨isSMulRegular_p hC, isAdicComplete_span_p hC, ?_⟩
    simp only [hτ]
    exact isPBasis_mk_coordinates hC
  have hcomp : IsAdicComplete (Ideal.span {(p : T), ∏ l, τ' (MvPolynomial.X l) ^ α' l}) T := by
    rw [hx]; exact hC.complete
  have hpos : ∀ l ∈ C.xs.map (Fin.castAddEmb e), 1 ≤ α' l := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hl
    simp only [α', Fin.castAddEmb_apply, Fin.append_left]
    exact C.α_pos i hi
  have hzero : ∀ l ∉ C.xs.map (Fin.castAddEmb e), α' l = 0 := by
    intro l hl
    refine Fin.addCases (fun i hi => ?_) (fun k _ => ?_) l hl
    · have : i ∉ C.xs := fun h => hi (Finset.mem_map.mpr ⟨i, h, rfl⟩)
      simp only [α', Fin.append_left]
      exact C.α_zero i this
    · simp only [α', Fin.append_right]
  refine ⟨⟨C.xs.map (Fin.castAddEmb e), C.xs_ne.map, τ', hfp, hT, α', hpos, hzero, ι (MvPolynomial.C C.g), hcomp⟩,
    fun i => ?_, fun k => ?_, rfl, fun i => ?_, fun k => ?_, rfl⟩
  · show τ' (MvPolynomial.X _) = _
    rw [hτ, coordinates, Fin.append_left]
  · show τ' (MvPolynomial.X _) = _
    rw [hτ, coordinates, Fin.append_right]
  · show Fin.append C.α (fun _ => 0) (Fin.castAdd e i) = C.α i
    rw [Fin.append_left]
  · show Fin.append C.α (fun _ => (0 : ℕ)) (Fin.natAdd n k) = 0
    rw [Fin.append_right]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
