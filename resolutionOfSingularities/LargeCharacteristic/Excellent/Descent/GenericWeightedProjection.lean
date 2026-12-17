import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.PBasisRegular
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.RealValuation
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Excellent.Defs

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

namespace GenericData

open IsLocalRing

universe u

variable {B : Type u} [CommRing B] (D : GenericData B)

private theorem genProj_zA_isPrime [D.P.IsPrime] (z : Ideal B) (hz : D.P ≤ z) [z.IsPrime] :
    (z.map (Ideal.Quotient.mk D.P)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hz)

private theorem genProj_comap_zA (z : Ideal B) (hz : D.P ≤ z) :
    z = (z.map (Ideal.Quotient.mk D.P)).comap (Ideal.Quotient.mk D.P) := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hz]

private theorem genProj_pi_surjective (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    [(z.map (Ideal.Quotient.mk D.P)).IsPrime] :
    Function.Surjective (Localization.localRingHom z (z.map (Ideal.Quotient.mk D.P))
      (Ideal.Quotient.mk D.P) (genProj_comap_zA D z hz)) := by
  intro y
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (z.map (Ideal.Quotient.mk D.P)).primeCompl y
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (s : D.A)
  have hs'z : s' ∈ z.primeCompl := by
    intro h
    apply s.2
    rw [← hs']
    exact Ideal.mem_map_of_mem _ h
  refine ⟨IsLocalization.mk' (Localization.AtPrime z) a' ⟨s', hs'z⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext hs'

private theorem genProj_pi_ker [hPp : D.P.IsPrime] (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    [(z.map (Ideal.Quotient.mk D.P)).IsPrime] :
    RingHom.ker (Localization.localRingHom z (z.map (Ideal.Quotient.mk D.P))
      (Ideal.Quotient.mk D.P) (genProj_comap_zA D z hz)) =
      D.P.map (algebraMap B (Localization.AtPrime z)) := by
  apply le_antisymm
  · intro r hr
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl r
    rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hr
    obtain ⟨⟨m, hm⟩, hmb⟩ := hr
    obtain ⟨m', rfl⟩ := Ideal.Quotient.mk_surjective m
    have hm'z : m' ∉ z := fun h => hm (Ideal.mem_map_of_mem _ h)
    have hmbP : m' * b ∈ D.P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hmb
    have hb : b ∈ D.P := (hPp.mem_or_mem hmbP).resolve_left fun h => hm'z (hz h)
    show IsLocalization.mk' (Localization.AtPrime z) b s ∈ _
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb)
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker, Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]

private theorem genProj_charP_A {p : ℕ} [Fact p.Prime] [CharP B p] [hPp : D.P.IsPrime] :
    CharP D.A p := by
  have : Nontrivial D.A := Ideal.Quotient.nontrivial_iff.mpr hPp.ne_top
  exact PBasisRegular.charP_of_cast_eq_zero (by
    rw [← map_natCast (Ideal.Quotient.mk D.P), CharP.cast_eq_zero, map_zero])

private theorem genProj_local_generators {p : ℕ} [Fact p.Prime] [IsNoetherianRing B] [CharP B p]
    [IsDomain B] [hPp : D.P.IsPrime] (hP : D.P.height = D.e) (hA : IsRegularRing D.A)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) :
    ∃ (f : ℕ) (a : Fin f → Localization.AtPrime z),
      (∀ j, a j ∈ maximalIdeal (Localization.AtPrime z)) ∧
      maximalIdeal (Localization.AtPrime z) =
        Ideal.span (Set.range (algebraMap B (Localization.AtPrime z) ∘ D.x) ∪
          Set.range (algebraMap B (Localization.AtPrime z) ∘ D.Y) ∪ Set.range a) ∧
      ((D.e + f : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime z) := by
  have := genProj_zA_isPrime D z hz
  have := genProj_charP_A D (p := p)
  have hsurj := genProj_pi_surjective D z hz
  have hker := genProj_pi_ker D z hz
  set π := Localization.localRingHom z (z.map (Ideal.Quotient.mk D.P)) (Ideal.Quotient.mk D.P)
    (genProj_comap_zA D z hz) with hπ
  have : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk D.P))) :=
    haveI := hA; inferInstance
  obtain ⟨f, t, hdim, hspan⟩ :=
    IsRegularLocalRing.exists_span_eq_maximalIdeal (Localization.AtPrime (z.map (Ideal.Quotient.mk D.P)))
  choose a ha using fun j => hsurj (t j)
  have hmax : maximalIdeal (Localization.AtPrime z) =
      (maximalIdeal (Localization.AtPrime (z.map (Ideal.Quotient.mk D.P)))).comap π := by
    have : ((maximalIdeal (Localization.AtPrime (z.map (Ideal.Quotient.mk D.P)))).comap π).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective π hsurj
    exact (IsLocalRing.eq_maximalIdeal this).symm
  have hat : π ∘ a = t := funext ha
  have hmapa : (Ideal.span (Set.range a)).map π =
      maximalIdeal (Localization.AtPrime (z.map (Ideal.Quotient.mk D.P))) := by
    rw [Ideal.map_span, ← Set.range_comp, hat, hspan]
  refine ⟨f, a, fun j => ?_, ?_, ?_⟩
  · rw [hmax, Ideal.mem_comap, ha, ← hspan]
    exact Ideal.subset_span ⟨j, rfl⟩
  · rw [hmax, ← hmapa, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, hker]
    unfold GenericData.P
    rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, Ideal.span_union,
      Ideal.span_union, Ideal.span_union, sup_comm]
  · have : IsDomain (Localization.AtPrime z) :=
      IsLocalization.isDomain_localization (M := z.primeCompl)
        (fun x hx => mem_nonZeroDivisors_of_ne_zero fun h => hx (h ▸ z.zero_mem))
    have hdisj : Disjoint (z.primeCompl : Set B) (D.P : Set B) :=
      Set.disjoint_left.mpr fun x hxc hxP => hxc (hz hxP)
    have hPO : (D.P.map (algebraMap B (Localization.AtPrime z))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl _ D.P hPp hdisj
    have h1 := height_add_ringKrullDim_quotient_le (D.P.map (algebraMap B (Localization.AtPrime z)))
    have h2 : (D.P.map (algebraMap B (Localization.AtPrime z))).height = D.e := by
      rw [IsLocalization.height_map_of_disjoint z.primeCompl D.P hdisj, hP]
    have h3 : ringKrullDim (Localization.AtPrime z ⧸ D.P.map (algebraMap B (Localization.AtPrime z))) =
        f := by
      rw [← hdim]
      exact ringKrullDim_eq_of_ringEquiv
        ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
    rw [h2, h3] at h1
    refine le_trans (le_of_eq ?_) h1
    push_cast
    rfl

end GenericData
section GenProjAbstract

open IsLocalRing MvPowerSeries
open scoped Pointwise

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

private theorem genProj_dim_lt {n : ℕ} {κ : Type*} [Field κ] (Φ : MvPowerSeries (Fin n) κ →+* R)
    (hf : Φ.Finite) (hker : RingHom.ker Φ ≠ ⊥) : ringKrullDim R < n := by
  have : IsDomain (MvPowerSeries (Fin n) κ) := NoZeroDivisors.to_isDomain _
  have hfk : (RingHom.kerLift Φ).Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker Φ))
    have hc : (RingHom.kerLift Φ).comp (Ideal.Quotient.mk (RingHom.ker Φ)) = Φ :=
      RingHom.ext fun v => RingHom.kerLift_mk Φ v
    rw [hc]
    exact hf
  letI := (RingHom.kerLift Φ).toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) κ ⧸ RingHom.ker Φ) R := hfk
  have : Algebra.IsIntegral (MvPowerSeries (Fin n) κ ⧸ RingHom.ker Φ) R :=
    Algebra.IsIntegral.of_finite _ _
  have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries (Fin n) κ ⧸ RingHom.ker Φ) (B := R)
    (RingHom.kerLift_injective Φ)
  have hV : ringKrullDim (MvPowerSeries (Fin n) κ) = n := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  have h2 := ringKrullDim_quotient_lt (RingHom.ker Φ) hker
    (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  rw [← h1, ← hV]
  exact h2

private theorem genProj_mem_pow_set {m : ℕ} {T : Set R} {xs : Fin m → R} {G : Set R}
    (hG : G = Set.range xs ∪ T) {J : Ideal R} (hT : T ⊆ (J : Set R)) :
    ∀ N : ℕ, ∀ q ∈ G ^ N, q ∈ J ∨ q ∈ Submonoid.closure (Set.range xs) := by
  intro N
  induction N with
  | zero =>
    intro q hq
    rw [pow_zero, Set.mem_one] at hq
    exact Or.inr (hq ▸ Submonoid.one_mem _)
  | succ N ih =>
    intro q hq
    rw [pow_succ] at hq
    obtain ⟨q1, hq1, g, hg, rfl⟩ := Set.mem_mul.mp hq
    rcases ih q1 hq1 with h | h
    · exact Or.inl (J.mul_mem_right _ h)
    · rw [hG] at hg
      rcases hg with ⟨i, rfl⟩ | hgT
      · exact Or.inr (Submonoid.mul_mem _ h (Submonoid.subset_closure ⟨i, rfl⟩))
      · exact Or.inl (J.mul_mem_left _ (hT hgT))

private theorem genProj_isProjection_surjective [IsAdicComplete (maximalIdeal R) R]
    (ι : ResidueField R →+* R) (hι : ∀ c, residue R (ι c) = c) {n m : ℕ} (t : Fin n → R)
    (ht : ∀ i, t i ∈ maximalIdeal R) (hdim : (n : WithBot ℕ∞) ≤ ringKrullDim R)
    (xs : Fin m → R) (hmax : maximalIdeal R = Ideal.span (Set.range xs ∪ Set.range t))
    (hrad : ∀ i, xs i ∈ (Ideal.span (Set.range t)).radical)
    (Φ : MvPowerSeries (Fin n) (ResidueField R) →+* R) (hΦ : Φ.comp C = ι)
    (hΦX : ∀ i, Φ (X i) = t i) :
    IsProjection R Φ ∧ Function.Surjective (MvPolynomial.eval₂Hom Φ xs) := by
  set J := Ideal.span (Set.range t) with hJ
  have hJm : J ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ht i)
  have hradJ : J.radical = maximalIdeal R := by
    apply le_antisymm
    · exact (Ideal.radical_mono hJm).trans (maximalIdeal.isMaximal R).isPrime.radical.le
    · rw [hmax, Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hrad i
      · exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
  have hfin : IsArtinianRing (R ⧸ J) := by
    have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJm)
    have : IsLocalRing (R ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    rw [isArtinianRing_iff_krullDimLE_zero]
    refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
    have hc : (Q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.IsPrime.comap _
    have hJQ : J ≤ Q.comap (Ideal.Quotient.mk J) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hmQ : maximalIdeal R ≤ Q.comap (Ideal.Quotient.mk J) := hradJ ▸ hc.radical_le_iff.mpr hJQ
    have hQm : Q = maximalIdeal (R ⧸ J) := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top)
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
        Ideal.map_le_iff_le_comap]
      exact hmQ
    rw [hQm]
    exact maximalIdeal.isMaximal _
  have hΦfin : Φ.Finite := finite_of_coefficientField ι hι t ht hfin Φ hΦ hΦX
  have hinj : Function.Injective Φ := by
    by_contra hni
    have hker : RingHom.ker Φ ≠ ⊥ := fun h => hni ((RingHom.injective_iff_ker_eq_bot Φ).mpr h)
    exact absurd (genProj_dim_lt Φ hΦfin hker) (not_lt.mpr hdim)
  have hmapmax : (maximalIdeal (MvPowerSeries (Fin n) (ResidueField R))).map Φ = J := by
    rw [mvPowerSeries_maximalIdeal_eq, Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun s => Ideal.span (Set.range s)) (funext hΦX)
  have hΦC : ∀ c, Φ (C c) = ι c := fun c => by rw [← hΦ]; rfl
  refine ⟨⟨hinj, ⟨fun v hv => ?_⟩, fun c => by rw [hΦC, hι], hΦfin⟩, ?_⟩
  · by_contra hnv
    have hvm : v ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField R)) :=
      (mem_maximalIdeal _).mpr hnv
    have h1 : Φ v ∈ J := hmapmax ▸ Ideal.mem_map_of_mem Φ hvm
    exact (mem_maximalIdeal _).mp (hJm h1) hv
  set S := (MvPolynomial.eval₂Hom Φ xs).range with hS
  have hSι : ∀ c, ι c ∈ S := fun c => ⟨MvPolynomial.C (C c), by simp [hΦC]⟩
  have hSx : Submonoid.closure (Set.range xs) ≤ S.toSubmonoid :=
    Submonoid.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, by simp⟩)
  have hpow : ∀ N : ℕ, maximalIdeal R ^ N =
      Submodule.span R ((Set.range xs ∪ Set.range t) ^ N) := fun N => by
    rw [hmax]
    exact Submodule.span_pow (R := R) _ N
  have key : ∀ N : ℕ, ∀ d : R, ∃ s ∈ S, d - s ∈ J ⊔ maximalIdeal R ^ N := by
    intro N
    induction N with
    | zero =>
      intro d
      refine ⟨0, S.zero_mem, ?_⟩
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
      trivial
    | succ N ih =>
      intro d
      obtain ⟨s, hs, hds⟩ := ih d
      obtain ⟨j, hj, q, hq, hjq⟩ := Submodule.mem_sup.mp hds
      have hP : ∀ q ∈ Submodule.span R ((Set.range xs ∪ Set.range t) ^ N), ∀ c : R,
          ∃ s ∈ S, c * q - s ∈ J ⊔ maximalIdeal R ^ (N + 1) := by
        intro q hq
        induction hq using Submodule.span_induction with
        | mem q hq =>
          intro c
          have hqN : q ∈ maximalIdeal R ^ N := by rw [hpow N]; exact Submodule.subset_span hq
          have hcm : c - ι (residue R c) ∈ maximalIdeal R := by
            rw [← residue_eq_zero_iff, map_sub, hι, sub_self]
          have hrest : (c - ι (residue R c)) * q ∈ J ⊔ maximalIdeal R ^ (N + 1) :=
            Ideal.mem_sup_right (by rw [pow_succ']; exact Ideal.mul_mem_mul hcm hqN)
          rcases genProj_mem_pow_set rfl (J := J) (fun _ h => Ideal.subset_span h) N q hq with
            hqJ | hqC
          · refine ⟨0, S.zero_mem, ?_⟩
            rw [sub_zero]
            exact Ideal.mem_sup_left (J.mul_mem_left c hqJ)
          · refine ⟨ι (residue R c) * q, S.mul_mem (hSι _) (hSx hqC), ?_⟩
            have : c * q - ι (residue R c) * q = (c - ι (residue R c)) * q := by ring
            rw [this]
            exact hrest
        | zero =>
          intro c
          exact ⟨0, S.zero_mem, by simp⟩
        | add q1 q2 _ _ h1 h2 =>
          intro c
          obtain ⟨s1, hs1, e1⟩ := h1 c
          obtain ⟨s2, hs2, e2⟩ := h2 c
          refine ⟨s1 + s2, S.add_mem hs1 hs2, ?_⟩
          have : c * (q1 + q2) - (s1 + s2) = (c * q1 - s1) + (c * q2 - s2) := by ring
          rw [this]
          exact Ideal.add_mem _ e1 e2
        | smul a q _ h =>
          intro c
          obtain ⟨s1, hs1, e1⟩ := h (c * a)
          refine ⟨s1, hs1, ?_⟩
          rw [smul_eq_mul, ← mul_assoc]
          exact e1
      rw [hpow N] at hq
      obtain ⟨s', hs', e'⟩ := hP q hq 1
      refine ⟨s + s', S.add_mem hs hs', ?_⟩
      have : d - (s + s') = j + (1 * q - s') := by linear_combination (-1 : R) * hjq
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hj) e'
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hradJ.ge
    (maximalIdeal R).fg_of_isNoetherianRing
  have key' : ∀ d, ∃ s ∈ S, d - s ∈ J := fun d => by
    obtain ⟨s, hs, h⟩ := key K d
    exact ⟨s, hs, by rwa [sup_eq_left.mpr hK] at h⟩
  letI := Φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField R)) R := hΦfin
  let Nsub : Submodule (MvPowerSeries (Fin n) (ResidueField R)) R :=
    Subalgebra.toSubmodule (MvPolynomial.aeval xs).range
  have hNS : ∀ s ∈ S, s ∈ Nsub := by
    rintro _ ⟨q, rfl⟩
    exact (Subalgebra.mem_toSubmodule _).mpr ⟨q, rfl⟩
  have hN : (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField R)) R) ≤
      Nsub ⊔ maximalIdeal (MvPowerSeries (Fin n) (ResidueField R)) • ⊤ := by
    intro d _
    obtain ⟨s, hs, hds⟩ := key' d
    rw [show d = s + (d - s) by ring]
    refine Submodule.add_mem_sup (hNS s hs) ?_
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, RingHom.algebraMap_toAlgebra, hmapmax]
    exact hds
  have htop := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hN
  intro d
  obtain ⟨q, hq⟩ := (Subalgebra.mem_toSubmodule _).mp (htop (Submodule.mem_top : d ∈ ⊤))
  exact ⟨q, by rw [← hq]; rfl⟩

private theorem genProj_sup_pow_le (L X M T : Ideal R) :
    ∀ N : ℕ, (∀ a b : ℕ, a + b = N → M * X ^ a * L ^ b ≤ T) → M * (L ⊔ X) ^ N ≤ T := by
  intro N
  induction N generalizing M with
  | zero =>
    intro h
    simpa using h 0 0 rfl
  | succ N ih =>
    intro h
    rw [pow_succ', ← mul_assoc, Ideal.mul_sup, Ideal.sup_mul]
    refine sup_le (ih (M * L) fun a b hab => ?_) (ih (M * X) fun a b hab => ?_)
    · have := h a (b + 1) (by omega)
      calc M * L * X ^ a * L ^ b = M * X ^ a * L ^ (b + 1) := by ring
        _ ≤ T := this
    · have := h (a + 1) b (by omega)
      calc M * X * X ^ a * L ^ b = M * X ^ (a + 1) * L ^ b := by ring
        _ ≤ T := this

private theorem genProj_reduction_step {μ n : ℕ} (hμ : 1 ≤ μ) (J L : Ideal R)
    (hL : L ≤ maximalIdeal R) (x : R) (hx : x ∈ maximalIdeal R)
    (hxμ : x ^ μ ∈ J * maximalIdeal R ^ (μ - 1))
    (hLn : L ^ (n + 1) ≤ J * maximalIdeal R ^ n) :
    (L ⊔ Ideal.span {x}) ^ (n + μ) ≤ J * maximalIdeal R ^ (n + μ - 1) := by
  have h := genProj_sup_pow_le L (Ideal.span {x}) ⊤ (J * maximalIdeal R ^ (n + μ - 1)) (n + μ)
  rw [Ideal.top_mul] at h
  refine h fun a b hab => ?_
  rw [Ideal.top_mul, Ideal.span_singleton_pow]
  have hXa : ∀ c, Ideal.span {x ^ c} ≤ maximalIdeal R ^ c := fun c =>
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hx c)
  by_cases ha : μ ≤ a
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
    have h1 : Ideal.span {x ^ (μ + a')} ≤ J * maximalIdeal R ^ (μ - 1) * maximalIdeal R ^ a' := by
      rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr hxμ) (hXa a')
    calc Ideal.span {x ^ (μ + a')} * L ^ b
        ≤ J * maximalIdeal R ^ (μ - 1) * maximalIdeal R ^ a' * maximalIdeal R ^ b :=
          Ideal.mul_mono h1 (Ideal.pow_right_mono hL b)
      _ = J * maximalIdeal R ^ (μ - 1 + a' + b) := by rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = J * maximalIdeal R ^ (n + μ - 1) := by congr 2; omega
  · have hb : n + 1 ≤ b := by omega
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    calc Ideal.span {x ^ a} * L ^ (n + 1 + b')
        = L ^ (n + 1) * (Ideal.span {x ^ a} * L ^ b') := by rw [pow_add]; ring
      _ ≤ J * maximalIdeal R ^ n * (maximalIdeal R ^ a * maximalIdeal R ^ b') :=
          Ideal.mul_mono hLn (Ideal.mul_mono (hXa a) (Ideal.pow_right_mono hL b'))
      _ = J * maximalIdeal R ^ (n + a + b') := by rw [mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = J * maximalIdeal R ^ (n + μ - 1) := by congr 2; omega

private theorem genProj_reduction {m μ : ℕ} (hμ : 1 ≤ μ) (J : Ideal R) (hJ : J ≤ maximalIdeal R)
    (xs : Fin m → R) (hxs : ∀ i, xs i ∈ maximalIdeal R)
    (hmax : maximalIdeal R = J ⊔ Ideal.span (Set.range xs))
    (hx : ∀ i, xs i ^ μ ∈ J * maximalIdeal R ^ (μ - 1)) :
    ∃ K : ℕ, maximalIdeal R ^ (K + 1) = J * maximalIdeal R ^ K := by
  classical
  have key : ∀ s : Finset (Fin m), (J ⊔ Ideal.span (xs '' (s : Set (Fin m)))) ^ (s.card * (μ - 1) + 1)
      ≤ J * maximalIdeal R ^ (s.card * (μ - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hL : J ⊔ Ideal.span (xs '' (s : Set (Fin m))) ≤ maximalIdeal R :=
        sup_le hJ (Ideal.span_le.mpr (by rintro _ ⟨j, -, rfl⟩; exact hxs j))
      have h := genProj_reduction_step hμ J _ hL (xs i) (hxs i) (hx i) ih
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.card_insert_of_notMem hi]
      have e1 : (s.card + 1) * (μ - 1) + 1 = s.card * (μ - 1) + μ := by
        obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      have e2 : (s.card + 1) * (μ - 1) = s.card * (μ - 1) + μ - 1 := by
        obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
        simp only [Nat.add_sub_cancel, add_mul, one_mul]
        omega
      rw [e1, e2, sup_comm (Ideal.span {xs i}), ← sup_assoc]
      exact h
  refine ⟨(Finset.univ : Finset (Fin m)).card * (μ - 1), le_antisymm ?_ ?_⟩
  · have h := key (Finset.univ : Finset (Fin m))
    rwa [Finset.coe_univ, Set.image_univ, ← hmax] at h
  · rw [pow_succ']
    exact Ideal.mul_mono_left hJ

private theorem genProj_pow_mem_of_relation {μ : ℕ} (J : Ideal R) (hJ : J ≤ maximalIdeal R) (x : R)
    (hx : x ∈ maximalIdeal R) (c : ℕ → R) (hc : ∀ l, 1 ≤ l → l ≤ μ → c l ∈ J ^ l)
    (hrel : x ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x ^ (μ - l) = 0) :
    x ^ μ ∈ J * maximalIdeal R ^ (μ - 1) := by
  rw [eq_neg_of_add_eq_zero_left hrel]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl1
  have h1 : c (1 + l') ∈ J * maximalIdeal R ^ l' := by
    have := hc _ hl1 hlμ
    rw [pow_add, pow_one] at this
    exact Ideal.mul_mono_right (Ideal.pow_right_mono hJ l') this
  have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow hx (μ - (1 + l')))
  rw [mul_assoc, ← pow_add] at h2
  have e : l' + (μ - (1 + l')) = μ - 1 := by omega
  rwa [e] at h2

end GenProjAbstract

section GenProjValuation

open Polynomial

private theorem genProj_lt_sum {F ι : Type*} [Field F] (w : RealValuation F) (γ : ℝ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, (γ : WithTop ℝ) < w (f i)) : (γ : WithTop ℝ) < w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, RealValuation.apply_zero]
    exact WithTop.coe_lt_top γ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (RealValuation.min_le_apply_add w _ _)

private theorem genProj_root_ge {F : Type*} [Field F] (w : RealValuation F) {μ : ℕ}
    (θ : F) (a : ℕ → F) (ha : ∀ l, 1 ≤ l → l ≤ μ → ((l : ℝ) : WithTop ℝ) ≤ w (a l))
    (hrel : θ ^ μ + ∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) = 0) : ((1 : ℝ) : WithTop ℝ) ≤ w θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hr1 : r < 1 := by
    rw [← hr] at hlt
    exact_mod_cast hlt
  have hpow : ∀ k : ℕ, w (θ ^ k) = (((k : ℝ) * r : ℝ) : WithTop ℝ) := by
    intro k
    rw [AddValuation.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : ((((μ : ℝ) * r) : ℝ) : WithTop ℝ) <
      w (∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l)) := by
    refine genProj_lt_sum w _ _ _ fun l hl => ?_
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    rw [RealValuation.apply_mul, hpow]
    have hal := ha l hl1 hlμ
    induction hx : w (a l) using WithTop.recTopCoe with
    | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe s =>
      rw [hx] at hal
      have hs : (l : ℝ) ≤ s := by exact_mod_cast hal
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hcast : ((μ - l : ℕ) : ℝ) = (μ : ℝ) - l := Nat.cast_sub hlμ
      rw [hcast]
      nlinarith
  have heq : θ ^ μ = -∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) := eq_neg_of_add_eq_zero_left hrel
  have h1 := congrArg w heq
  rw [AddValuation.map_neg, hpow] at h1
  rw [← h1] at hsum
  exact lt_irrefl _ hsum

private theorem genProj_coeff_mem {V : Type*} [CommRing V] [IsDomain V] {R : Type*} [CommRing R]
    [Algebra V R] [Module.Finite V R] (I : ℝ → Ideal V) (hI0 : I 0 = ⊤)
    (v : RealValuation (FractionRing V))
    (hv : ∀ (g : V) (a : ℝ), ((a : WithTop ℝ) ≤ v (algebraMap V (FractionRing V) g) ↔ g ∈ I a))
    {μ : ℕ} (x : R) (c : ℕ → R)
    (hc : ∀ l : ℕ, 1 ≤ l → l ≤ μ → c l ∈ (I l).map (algebraMap V R))
    (hrel : x ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x ^ (μ - l) = 0)
    (P : V[X]) (hP : P.map (algebraMap V (FractionRing V)) = genericCharpoly V R x) :
    ∀ l : ℕ, 1 ≤ l → l ≤ P.natDegree → P.coeff (P.natDegree - l) ∈ I l := by
  classical
  obtain ⟨w, hw⟩ := RealValuation.exists_extension (L := FractionRing V)
    (E := AlgebraicClosure (FractionRing V)) v
  have hV0 : ∀ a : V, 0 ≤ w (algebraMap V (AlgebraicClosure (FractionRing V)) a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply V (FractionRing V) (AlgebraicClosure (FractionRing V)), hw]
    have h := (hv a 0).mpr (by rw [hI0]; trivial)
    exact_mod_cast h
  have hroot : ∀ gp : GeometricPoint V R, ((1 : ℝ) : WithTop ℝ) ≤ w (gp x) := by
    intro gp
    have hcg : ∀ l, 1 ≤ l → l ≤ μ → ((l : ℝ) : WithTop ℝ) ≤ w (gp (c l)) := by
      intro l hl1 hlμ
      suffices hsuff : ∀ y ∈ (I l).map (algebraMap V R), ((l : ℝ) : WithTop ℝ) ≤ w (gp y) from
        hsuff _ (hc l hl1 hlμ)
      intro y hy
      rw [Ideal.map] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g0, hg0, rfl⟩ := hy
        rw [AlgHom.commutes,
          IsScalarTower.algebraMap_apply V (FractionRing V) (AlgebraicClosure (FractionRing V)), hw]
        exact (hv g0 l).mpr hg0
      | zero =>
        rw [map_zero, RealValuation.apply_zero]
        exact le_top
      | add y1 y2 _ _ h1 h2 =>
        rw [map_add]
        exact le_trans (le_min h1 h2) (RealValuation.min_le_apply_add w _ _)
      | smul a y _ h =>
        rw [smul_eq_mul, map_mul, RealValuation.apply_mul]
        have ha : 0 ≤ w (gp a) :=
          RealValuation.nonneg_of_isIntegral w hV0 ((Algebra.IsIntegral.isIntegral a).map gp)
        calc ((l : ℝ) : WithTop ℝ) = 0 + ((l : ℝ) : WithTop ℝ) := (zero_add _).symm
          _ ≤ w (gp a) + w (gp y) := add_le_add ha h
    refine genProj_root_ge w (gp x) (fun l => gp (c l)) hcg ?_
    have := congrArg gp hrel
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  obtain ⟨S, mult, hS, -, -, hprod⟩ := genericCharpoly_eq_prod_geometricPoint (R := V) (E := R)
  have hmonic : (genericCharpoly V R x).Monic := genericCharpoly_monic (R := V) (E := R) x
  have hs : ((genericCharpoly V R x).map
      (algebraMap (FractionRing V) (AlgebraicClosure (FractionRing V)))).Splits :=
    IsAlgClosed.splits _
  have hall := (weakNewton_roots_ge_iff v w hw hmonic hs 1).mp (by
    intro θ hθ
    rw [hprod x, Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_prod] at hθ
    obtain ⟨gp, -, hgp⟩ := Finset.prod_eq_zero_iff.mp hθ.2
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hgp
    have hθg : θ = gp x := by
      by_contra hne
      exact pow_ne_zero _ (sub_ne_zero.mpr hne) hgp
    rw [hθg]
    exact hroot gp)
  have hinjK := IsFractionRing.injective V (FractionRing V)
  have hdeg : P.natDegree = (genericCharpoly V R x).natDegree := by
    rw [← hP, Polynomial.natDegree_map_eq_of_injective hinjK]
  intro l hl1 hl
  have h := hall l (hdeg ▸ hl)
  rw [← hdeg, ← hP, Polynomial.coeff_map, mul_one] at h
  exact (hv _ l).mp h

end GenProjValuation

section GenProjAssembly

open IsLocalRing

private theorem genProj_weighted_le_pow {O : Type*} [CommRing O] {e : ℕ} (Y : Fin e → O)
    (w : Fin e → ℝ) (hw1 : ∀ j, w j ≤ 1) (l : ℕ) :
    weightedMonomialIdeal Y w l ≤ Ideal.span (Set.range Y) ^ l := by
  classical
  rw [weightedMonomialIdeal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hsum : l ≤ ∑ j, b j := by
    have : (l : ℝ) ≤ ∑ j, (b j : ℝ) := hb.trans (Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hw1 j) (Nat.cast_nonneg (α := ℝ) (b j))
      simpa using this)
    exact_mod_cast this
  refine Ideal.pow_le_pow_right hsum ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _

private theorem genProj_prod_X_mem {σ : Type*} [Fintype σ] {e : ℕ} {κ : Type*} [Field κ] (wt : σ → ℝ)
    (hwt : ∀ s, 0 ≤ wt s) (τ : Fin e → σ) (b : Fin e → ℕ) :
    (∏ j, (MvPowerSeries.X (τ j) : MvPowerSeries σ κ) ^ b j) ∈
      (Centre.standard (k := κ) wt hwt).ideal (∑ j, (b j : ℝ) * wt (τ j)) := by
  classical
  have hpow : ∀ (s : σ) (c : ℕ), (MvPowerSeries.X s : MvPowerSeries σ κ) ^ c ∈
      (Centre.standard (k := κ) wt hwt).ideal ((c : ℝ) * wt s) := by
    intro s c
    induction c with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, (Centre.standard (k := κ) wt hwt).ideal_of_nonpos le_rfl]
      trivial
    | succ c ih =>
      rw [pow_succ]
      have := (Centre.standard (k := κ) wt hwt).ideal_mul_le ((c : ℝ) * wt s) (wt s)
        (Ideal.mul_mem_mul ih (Centre.standard_X_mem_ideal wt hwt s))
      convert this using 2
      push_cast
      ring
  have key : ∀ S : Finset (Fin e), (∏ j ∈ S, (MvPowerSeries.X (τ j) : MvPowerSeries σ κ) ^ b j) ∈
      (Centre.standard (k := κ) wt hwt).ideal (∑ j ∈ S, (b j : ℝ) * wt (τ j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty,
        (Centre.standard (k := κ) wt hwt).ideal_of_nonpos le_rfl]
      trivial
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact (Centre.standard (k := κ) wt hwt).ideal_mul_le _ _ (Ideal.mul_mem_mul (hpow _ _) ih)
  exact key Finset.univ

private theorem genProj_rename_projection {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    {σ : Type*} [Fintype σ] (eσ : σ ≃ Fin n) (Φ : MvPowerSeries (Fin n) (ResidueField R) →+* R)
    (hΦ : IsProjection R Φ) (xs : Fin m → R)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom Φ xs)) :
    IsProjection R (Φ.comp (MvPowerSeries.renameEquiv (ResidueField R) eσ).toRingHom) ∧
      Function.Surjective (MvPolynomial.eval₂Hom
        (Φ.comp (MvPowerSeries.renameEquiv (ResidueField R) eσ).toRingHom) xs) := by
  set ρ := MvPowerSeries.renameEquiv (ResidueField R) eσ with hρ
  refine ⟨⟨hΦ.injective.comp ρ.injective, ⟨fun v hv => ?_⟩, fun c => ?_, ?_⟩, fun d => ?_⟩
  · have h1 : IsUnit (ρ v) := hΦ.isLocalHom.map_nonunit _ hv
    have h2 := h1.map ρ.symm
    rwa [AlgEquiv.symm_apply_apply] at h2
  · change residue R (Φ (ρ (MvPowerSeries.C c))) = c
    have hC : ρ (MvPowerSeries.C c) = MvPowerSeries.C c := MvPowerSeries.rename_C _ c
    rw [hC]
    exact hΦ.residue_apply_C c
  · exact hΦ.finite.comp (RingHom.Finite.of_surjective _ ρ.surjective)
  · obtain ⟨q, hq⟩ := hs d
    refine ⟨MvPolynomial.map ρ.symm.toRingHom q, ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, ← hq, MvPolynomial.coe_eval₂Hom]
    congr 1
    ext v
    simp

end GenProjAssembly

namespace GenericData

open IsLocalRing

universe u

variable {B : Type u} [CommRing B] (D : GenericData B)

theorem genericProjection_core (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsNoetherianRing B] [Algebra k B] [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (z : Ideal B)
    [z.IsPrime] (hz : D.P ≤ z) :
    ∃ (f : ℕ) (a : Fin f → Localization.AtPrime z),
      (∀ j, a j ∈ maximalIdeal (Localization.AtPrime z)) ∧
      ∀ (σ : Type) [Fintype σ] (τ : σ ≃ Fin D.e ⊕ Fin f),
      ∃ φ : MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))) →+*
          Completion (Localization.AtPrime z),
        IsProjection (Completion (Localization.AtPrime z)) φ ∧
        (∀ s, φ (MvPowerSeries.X s) = Sum.elim (fun j =>
          algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
            (algebraMap B (Localization.AtPrime z) (D.Y j)))
          (fun t => algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
            (τ s)) ∧
        Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
          algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
            (algebraMap B (Localization.AtPrime z) (D.x i))) ∧
        IsReductionProjection (Completion (Localization.AtPrime z)) φ ∧
        ∃ sys : MonicSystem (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
            (Fin D.m),
          IsCharacteristicSystem (Completion (Localization.AtPrime z)) φ (fun i =>
            algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
              (algebraMap B (Localization.AtPrime z) (D.x i))) sys ∧
          ∃ hw : ∀ s, 0 ≤ Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => (0 : ℝ)) (τ s),
            sys.Admissible 0 (Centre.standard
              (fun s => Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => (0 : ℝ)) (τ s)) hw) := by
  classical
  have hCharB : CharP B p := PBasisRegular.charP_of_cast_eq_zero (by
    rw [← map_natCast (algebraMap k B), CharP.cast_eq_zero, map_zero])
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl (Localization.AtPrime z) inferInstance
  have hCharO : CharP (Localization.AtPrime z) p := PBasisRegular.charP_of_cast_eq_zero (by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z)), CharP.cast_eq_zero, map_zero])
  have : IsNoetherianRing (Completion (Localization.AtPrime z)) :=
    completion_isNoetherianRing (Localization.AtPrime z) p
  have hcompl := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z)
  have : IsAdicComplete (maximalIdeal (Completion (Localization.AtPrime z)))
      (Completion (Localization.AtPrime z)) := hcompl.isAdicComplete
  have hCharD : CharP (Completion (Localization.AtPrime z)) p :=
    PBasisRegular.charP_of_cast_eq_zero (by
      rw [← map_natCast (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))),
        CharP.cast_eq_zero, map_zero])
  have hCharK : CharP (ResidueField (Completion (Localization.AtPrime z))) p :=
    PBasisRegular.charP_of_cast_eq_zero (by
      rw [← map_natCast (residue (Completion (Localization.AtPrime z))), CharP.cast_eq_zero,
        map_zero])
  obtain ⟨ιc, hιc⟩ := exists_coefficientField (p := p) (D := Completion (Localization.AtPrime z))
  obtain ⟨f, a, ha, hmaxO, hdimO⟩ := genProj_local_generators D (p := p) hP hA z hz
  refine ⟨f, a, ha, fun σ _ τ => ?_⟩
  set tc : B →+* Completion (Localization.AtPrime z) :=
    (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
      (algebraMap B (Localization.AtPrime z)) with htc
  set xs : Fin D.m → Completion (Localization.AtPrime z) := fun i => tc (D.x i) with hxs
  set Yh : Fin D.e → Completion (Localization.AtPrime z) := fun j => tc (D.Y j) with hYh
  set uz : Fin f → Completion (Localization.AtPrime z) :=
    fun j => algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a j) with huz
  set tσ : σ → Completion (Localization.AtPrime z) := fun s => Sum.elim Yh uz (τ s) with htσ
  set eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ with heσ
  set t : Fin (Fintype.card σ) → Completion (Localization.AtPrime z) := fun s => tσ (eσ.symm s)
    with ht
  have hranget : Set.range t = Set.range Yh ∪ Set.range uz := by
    rw [show t = Sum.elim Yh uz ∘ (τ ∘ eσ.symm) from rfl, (τ.surjective.comp eσ.symm.surjective).range_comp,
      Set.Sum.elim_range]
  have hcard : Fintype.card σ = D.e + f := by
    rw [Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hmaxD : maximalIdeal (Completion (Localization.AtPrime z)) =
      Ideal.span (Set.range xs ∪ Set.range t) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    refine (congrArg (Ideal.map (algebraMap (Localization.AtPrime z)
      (Completion (Localization.AtPrime z)))) hmaxO).trans ?_
    rw [Ideal.map_span, Set.image_union, Set.image_union,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, hranget, Set.union_assoc]
    rfl
  have hmemD : ∀ y ∈ Set.range xs ∪ Set.range t, y ∈ maximalIdeal (Completion (Localization.AtPrime z)) :=
    fun y hy => by
      rw [hmaxD]
      exact Ideal.subset_span hy
  have htm : ∀ s, t s ∈ maximalIdeal (Completion (Localization.AtPrime z)) :=
    fun s => hmemD _ (Or.inr ⟨s, rfl⟩)
  have hxm : ∀ i, xs i ∈ maximalIdeal (Completion (Localization.AtPrime z)) :=
    fun i => hmemD _ (Or.inl ⟨i, rfl⟩)
  have hdimD : ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Completion (Localization.AtPrime z)) := by
    rw [completion_ringKrullDim (Localization.AtPrime z) p, hcard]
    exact hdimO
  set J := Ideal.span (Set.range t) with hJ
  have hJm : J ≤ maximalIdeal (Completion (Localization.AtPrime z)) :=
    Ideal.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact htm s)
  have hwY1 : ∀ j, (D.n j : ℝ) / D.N ≤ 1 := fun j => by
    rw [div_le_one (by exact_mod_cast D.N_pos)]
    exact_mod_cast D.n_le j
  have hYJ : Ideal.span (Set.range Yh) ≤ J := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨eσ (τ.symm (Sum.inl j)), by simp [ht, htσ]⟩)
  have hcJ : ∀ i l, 1 ≤ l → l ≤ D.μ → tc (D.c i l) ∈ J ^ l := by
    intro i l hl1 hlμ
    have h1 := genProj_weighted_le_pow D.Y (fun j => (D.n j : ℝ) / D.N) hwY1 l
      (by exact_mod_cast D.c_mem i l hl1 hlμ)
    have h2 := Ideal.mem_map_of_mem tc h1
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h2
    exact Ideal.pow_right_mono hYJ l h2
  have hrelD : ∀ i, xs i ^ D.μ + ∑ l ∈ Finset.Icc 1 D.μ, tc (D.c i l) * xs i ^ (D.μ - l) = 0 := by
    intro i
    have := congrArg tc (D.relation i)
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  have hxpow : ∀ i, xs i ^ D.μ ∈ J * maximalIdeal (Completion (Localization.AtPrime z)) ^ (D.μ - 1) :=
    fun i => genProj_pow_mem_of_relation J hJm (xs i) (hxm i) (fun l => tc (D.c i l)) (hcJ i)
      (hrelD i)
  have hrad : ∀ i, xs i ∈ J.radical := by
    intro i
    have h1 : xs i ^ D.μ ∈ J := Ideal.mul_le_left (hxpow i)
    exact ⟨D.μ, h1⟩
  obtain ⟨Φ₀, ⟨hΦC, hΦX, -⟩, -⟩ :=
    substitution_existsUnique ιc (maximalIdeal (Completion (Localization.AtPrime z))) t htm
  obtain ⟨hproj₀, hsurj₀⟩ :=
    genProj_isProjection_surjective ιc hιc t htm hdimD xs hmaxD hrad Φ₀ hΦC hΦX
  obtain ⟨hproj, hsurj⟩ := genProj_rename_projection eσ Φ₀ hproj₀ xs hsurj₀
  set Φ := Φ₀.comp (MvPowerSeries.renameEquiv
    (ResidueField (Completion (Localization.AtPrime z))) eσ).toRingHom with hΦdef
  have hΦσX : ∀ s, Φ (MvPowerSeries.X s) = tσ s := by
    intro s
    have h1 : (MvPowerSeries.renameEquiv (ResidueField (Completion (Localization.AtPrime z))) eσ)
        (MvPowerSeries.X s) = MvPowerSeries.X (eσ s) := MvPowerSeries.rename_X _ s
    change Φ₀ ((MvPowerSeries.renameEquiv (ResidueField (Completion (Localization.AtPrime z))) eσ)
      (MvPowerSeries.X s)) = tσ s
    rw [h1, hΦX]
    simp [ht]
  have hmaxD' : maximalIdeal (Completion (Localization.AtPrime z)) = J ⊔ Ideal.span (Set.range xs) := by
    rw [hmaxD, Ideal.span_union, sup_comm]
  have hred : ∃ K, maximalIdeal (Completion (Localization.AtPrime z)) ^ (K + 1) =
      J * maximalIdeal (Completion (Localization.AtPrime z)) ^ K := by
    rcases Nat.eq_zero_or_pos D.m with h0 | hpos
    · exact genProj_reduction (μ := 1) le_rfl J hJm xs hxm hmaxD' (fun i => absurd i.2 (by omega))
    · have hμ : 1 ≤ D.μ := by
        by_contra hμ0
        have h0μ : D.μ = 0 := by omega
        have := D.relation ⟨0, hpos⟩
        rw [h0μ] at this
        simp at this
      exact genProj_reduction hμ J hJm xs hxm hmaxD' hxpow
  have hpi : projectionIdeal (Completion (Localization.AtPrime z)) Φ = J := by
    show Ideal.span (Set.range fun i => Φ (MvPowerSeries.X i)) = J
    rw [show (fun i => Φ (MvPowerSeries.X i)) = tσ from funext hΦσX, hJ]
    congr 1
    rw [ht, show (fun s => tσ (eσ.symm s)) = tσ ∘ eσ.symm from rfl, eσ.symm.surjective.range_comp]
  refine ⟨Φ, hproj, hΦσX, hsurj, ⟨hproj, by obtain ⟨K, hK⟩ := hred; exact ⟨K, by rw [hpi]; exact hK⟩⟩, ?_⟩
  letI := Φ.toAlgebra
  have : IsDomain (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z)))) :=
    NoZeroDivisors.to_isDomain _
  have hfinM : Module.Finite (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
      (Completion (Localization.AtPrime z)) := hproj.finite
  have : IsIntegrallyClosed
      (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z)))) :=
    mvPowerSeries_isIntegrallyClosed _
  choose P hP' using fun i => exists_genericCharpoly_eq_map
    (R := MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
    (E := Completion (Localization.AtPrime z)) (xs i)
  have hinjK := IsFractionRing.injective
    (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
    (FractionRing (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z)))))
  have hrank : 0 < genericRank
      (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
      (Completion (Localization.AtPrime z)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨r, hr, hr1⟩ := (genericRank_eq_zero_iff).mp h0
    have h1 := hr1 1
    rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at h1
    exact hr (hproj.injective (by rw [h1, map_zero]))
  let sys : MonicSystem (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
      (Fin D.m) :=
    { deg := genericRank
        (MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z))))
        (Completion (Localization.AtPrime z))
      f := P
      monic := fun i => Polynomial.monic_of_injective hinjK (by
        rw [hP' i]
        exact genericCharpoly_monic _)
      natDegree_eq := fun i => by
        rw [← Polynomial.natDegree_map_eq_of_injective hinjK, hP' i, genericCharpoly_natDegree]
      deg_pos := hrank }
  have hchar : IsCharacteristicSystem (Completion (Localization.AtPrime z)) Φ xs sys :=
    { deg_eq := rfl
      map_eq := fun i => by
        unfold projectionCharpoly
        rw [dif_pos hfinM]
        exact hP' i }
  set wt : σ → ℝ := fun s => Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => (0 : ℝ)) (τ s)
    with hwt
  have hwt0 : ∀ s, 0 ≤ wt s := fun s => by
    rcases h : τ s with j | j
    · simp only [hwt, h, Sum.elim_inl]
      positivity
    · simp only [hwt, h, Sum.elim_inr, le_refl]
  have hwt1 : ∀ s, wt s ≤ 1 := fun s => by
    rcases h : τ s with j | j
    · simp only [hwt, h, Sum.elim_inl]
      exact hwY1 j
    · simp only [hwt, h, Sum.elim_inr]
      exact zero_le_one
  obtain ⟨v, hv⟩ := (Centre.standard (k := ResidueField (Completion (Localization.AtPrime z)))
    wt hwt0).exists_realValuation_fractionRing
  have hcI : ∀ i l, 1 ≤ l → l ≤ D.μ → tc (D.c i l) ∈
      ((Centre.standard (k := ResidueField (Completion (Localization.AtPrime z))) wt hwt0).ideal l).map Φ := by
    intro i l hl1 hlμ
    have h2 := Ideal.mem_map_of_mem tc (D.c_mem i l hl1 hlμ)
    rw [weightedMonomialIdeal, Ideal.map_span] at h2
    refine (Ideal.span_le.mpr ?_) h2
    rintro _ ⟨g, ⟨bb, hbb, rfl⟩, rfl⟩
    have hΦprod : Φ (∏ j, (MvPowerSeries.X (τ.symm (Sum.inl j)) :
        MvPowerSeries σ (ResidueField (Completion (Localization.AtPrime z)))) ^ bb j) =
        tc (∏ j, D.Y j ^ bb j) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, map_pow, hΦσX]
      simp [htσ, Yh]
    rw [← hΦprod]
    refine Ideal.mem_map_of_mem Φ ((Centre.standard wt hwt0).ideal_antitone ?_
      (genProj_prod_X_mem wt hwt0 (fun j => τ.symm (Sum.inl j)) bb))
    simpa [hwt] using hbb
  have hadm : sys.Admissible 0 (Centre.standard wt hwt0) := by
    refine ⟨hwt1, fun i l hl1 hl => ?_⟩
    simp only [Pi.zero_apply, Polynomial.taylor_zero]
    have hdeg : (P i).natDegree = sys.deg := sys.natDegree_eq i
    have h := genProj_coeff_mem (Centre.standard wt hwt0).ideal
      ((Centre.standard wt hwt0).ideal_of_nonpos le_rfl) v hv (μ := D.μ) (xs i)
      (fun l => tc (D.c i l)) (hcI i) (hrelD i) (P i) (hP' i) l hl1 (hdeg ▸ hl)
    rwa [hdeg] at h
  exact ⟨sys, hchar, hwt0, hadm⟩

theorem genericProjection_exists (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsNoetherianRing B] [Algebra k B] [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (z : Ideal B)
    [z.IsPrime] (hz : D.P ≤ z) :
    ∃ (f : ℕ) (F : WeightedProjection (Completion (Localization.AtPrime z)))
      (σ : Fin F.n ≃ Fin D.e ⊕ Fin f) (uz : Fin f → Completion (Localization.AtPrime z)),
      (∀ s, F.φ (MvPowerSeries.X s) = Sum.elim (fun j =>
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (D.Y j))) uz (σ s)) ∧
      (∀ s, F.w s = Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => 0) (σ s)) ∧
      (∃ hm : F.m = D.m, ∀ i : Fin D.m, F.x (Fin.cast hm.symm i) =
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (D.x i))) ∧
      IsReductionProjection (Completion (Localization.AtPrime z)) F.φ := by
  obtain ⟨f, a, -, hcore⟩ := genericProjection_core D k hP hA z hz
  obtain ⟨Φ, hproj, hΦX, hsurj, hred, sys, hchar, hw, hadm⟩ :=
    hcore (Fin (D.e + f)) finSumFinEquiv.symm
  let F : WeightedProjection (Completion (Localization.AtPrime z)) :=
    { n := D.e + f
      φ := Φ
      isProjection := hproj
      w := fun s => Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => (0 : ℝ)) (finSumFinEquiv.symm s)
      w_nonneg := hw
      m := D.m
      x := fun i => algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))
      surjective_eval := hsurj
      system := sys
      isCharacteristicSystem := hchar
      admissible := hadm }
  exact ⟨f, F, finSumFinEquiv.symm, fun t => algebraMap (Localization.AtPrime z)
    (Completion (Localization.AtPrime z)) (a t), hΦX, fun s => rfl, ⟨rfl, fun i => rfl⟩, hred⟩

end GenericData

end Descent

end LargeCharacteristic.Excellent

end
