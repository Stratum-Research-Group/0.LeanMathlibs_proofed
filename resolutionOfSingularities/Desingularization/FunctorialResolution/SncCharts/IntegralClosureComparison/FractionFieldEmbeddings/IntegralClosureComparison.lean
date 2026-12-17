import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.IntegralClosureComparison
open IsLocalRing Polynomial

universe u

section

section

variable {R : Type u} [CommRing R] [IsDomain R]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing (j : R) (hj : j ≠ 0) : Localization.Away j →+* FractionRing R :=
  IsLocalization.Away.lift j (g := algebraMap R (FractionRing R))
    (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hj))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap (j : R) (hj : j ≠ 0) (a : R) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj (algebraMap R _ a) = algebraMap R (FractionRing R) a :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_invSelf (j : R) (hj : j ≠ 0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj (IsLocalization.Away.invSelf (S := Localization.Away j) j) = (algebraMap R (FractionRing R) j)⁻¹ := by
  have h := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj) (IsLocalization.Away.mul_invSelf (S := Localization.Away j) j)
  rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_injective (j : R) (hj : j ≠ 0) : Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers j) x
  have h := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj) (IsLocalization.mk'_spec (Localization.Away j) a s)
  rw [map_mul, hx, zero_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap] at h
  have ha : a = 0 := IsFractionRing.injective R (FractionRing R) (h.symm.trans (map_zero _).symm)
  show IsLocalization.mk' (Localization.Away j) a s = 0
  rw [ha, IsLocalization.mk'_zero]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_mem_of_mem_blowupChart (J : Ideal R) (j : R) (hj : j ≠ 0) (S : Subring (FractionRing R))
    (hR : ∀ r : R, algebraMap R (FractionRing R) r ∈ S)
    (hg : ∀ x ∈ J, algebraMap R (FractionRing R) x * (algebraMap R (FractionRing R) j)⁻¹ ∈ S)
    (a : Localization.Away j) (ha : a ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) : _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j hj a ∈ S := by
  unfold _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_invSelf]
    exact hg b hb
  | algebraMap r => rw [_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap]; exact hR r
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.algebraMap_mul_inv_pow_mem (J : Ideal R) (j : R) (S : Subring (FractionRing R))
    (hR : ∀ r : R, algebraMap R (FractionRing R) r ∈ S)
    (hg : ∀ x ∈ J, algebraMap R (FractionRing R) x * (algebraMap R (FractionRing R) j)⁻¹ ∈ S) :
    ∀ k : ℕ, ∀ c ∈ J ^ k, algebraMap R (FractionRing R) c * ((algebraMap R (FractionRing R) j) ^ k)⁻¹ ∈ S
  | 0 => fun c _ => by rw [pow_zero, inv_one, mul_one]; exact hR c
  | k + 1 => fun c hc => by
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on hc (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have e : algebraMap R (FractionRing R) (x * y) * ((algebraMap R (FractionRing R) j) ^ (k + 1))⁻¹ =
          (algebraMap R (FractionRing R) x * (algebraMap R (FractionRing R) j)⁻¹) *
          (algebraMap R (FractionRing R) y * ((algebraMap R (FractionRing R) j) ^ k)⁻¹) := by
        rw [map_mul, pow_succ', mul_inv]; ring
      rw [e]
      exact S.mul_mem (hg x hx) (algebraMap_mul_inv_pow_mem J j S hR hg k y hy)
    · rw [map_add, add_mul]; exact S.add_mem hx hy

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing (P : Ideal A) [P.IsPrime] (φ : A →+* FractionRing R) (hφ : Function.Injective φ) :
    Localization.AtPrime P →+* FractionRing R :=
  IsLocalization.lift (M := P.primeCompl) (g := φ) fun s => isUnit_iff_ne_zero.2 fun h =>
    s.2 ((hφ (h.trans (map_zero φ).symm)) ▸ P.zero_mem)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap (P : Ideal A) [P.IsPrime] (φ : A →+* FractionRing R) (hφ : Function.Injective φ) (a : A) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing P φ hφ (algebraMap A _ a) = φ a :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_injective (P : Ideal A) [P.IsPrime] (φ : A →+* FractionRing R) (hφ : Function.Injective φ) :
    Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing P φ hφ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  have h := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing P φ hφ) (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
  rw [map_mul, hx, zero_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap] at h
  have ha : a = 0 := hφ (h.symm.trans (map_zero _).symm)
  show IsLocalization.mk' (Localization.AtPrime P) a s = 0
  rw [ha, IsLocalization.mk'_zero]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.exists_apply_eq_of_monic_root {O : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (g : O →+* FractionRing R)
    (hg : Function.Injective g) (hR : ∀ r : R, ∃ o, g o = algebraMap R (FractionRing R) r) {x : FractionRing R}
    (p : O[X]) (hp : p.Monic) (hx : p.eval₂ g x = 0) : ∃ y, g y = x := by
  letI := g.toAlgebra
  have : FaithfulSMul O (FractionRing R) := (faithfulSMul_iff_algebraMap_injective O _).2 hg
  have : IsFractionRing O (FractionRing R) := IsFractionRing.of_field O _ fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R z
    obtain ⟨oa, hoa⟩ := hR a
    obtain ⟨ob, hob⟩ := hR b
    exact ⟨oa, ob, by rw [RingHom.algebraMap_toAlgebra, hoa, hob]⟩
  exact (IsIntegrallyClosed.isIntegral_iff (R := O) (K := FractionRing R)).1 ⟨p, hp, hx⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.exists_apply_eq_of_pow {O : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (g : O →+* FractionRing R)
    (hg : Function.Injective g) (hR : ∀ r : R, ∃ o, g o = algebraMap R (FractionRing R) r) {x : FractionRing R}
    {e : ℕ} (he : 0 < e) (hx : ∃ o, g o = x ^ e) : ∃ y, g y = x := by
  letI := g.toAlgebra
  have : FaithfulSMul O (FractionRing R) := (faithfulSMul_iff_algebraMap_injective O _).2 hg
  have : IsFractionRing O (FractionRing R) := IsFractionRing.of_field O _ fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R z
    obtain ⟨oa, hoa⟩ := hR a
    obtain ⟨ob, hob⟩ := hR b
    exact ⟨oa, ob, by rw [RingHom.algebraMap_toAlgebra, hoa, hob]⟩
  obtain ⟨o, ho⟩ := hx
  refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := O) he ?_
  rw [← ho]
  exact isIntegral_algebraMap

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.hasNormalCrossingsOnBlowup_of_le_integralClosure_pow {R : Type u} [CommRing R] [IsDomain R] (I I' : Ideal R) (t : R) (e : ℕ) (he : 1 ≤ e)
    (hpow : ∀ x ∈ I, x ^ e ∈ I') (hicl : I' ≤ _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ e))
    (hR : _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter I t) (hR' : _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter I' t) (hS' : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup I' t) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup I t := by
  intro j hj Q hQt
  by_cases h0 : j = 0
  · have : Subsingleton (Localization.Away j) :=
      IsLocalization.subsingleton (M := Submonoid.powers j) ⟨1, by show j ^ 1 = 0; rw [pow_one, h0]⟩
    have : Subsingleton (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Localization.Away j) b)⟩
    exact absurd (Subsingleton.elim (⊤ : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j)) Q.asIdeal) (Q.2.ne_top ∘ Eq.symm)
  have hje : j ^ e ≠ 0 := pow_ne_zero _ h0
  have hjeI : j ^ e ∈ I' := hpow j hj
  let φ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j →+* FractionRing R := (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j h0).comp (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j).val.toRingHom
  let φ' : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e) →+* FractionRing R := (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing (j ^ e) hje).comp (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)).val.toRingHom
  have hφ : Function.Injective φ := (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_injective j h0).comp Subtype.val_injective
  have hφ' : Function.Injective φ' := (_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_injective (j ^ e) hje).comp Subtype.val_injective
  have hφR : ∀ r : R, φ (algebraMap R _ r) = algebraMap R (FractionRing R) r := fun r => _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap j h0 r
  have hφR' : ∀ r : R, φ' (algebraMap R _ r) = algebraMap R (FractionRing R) r := fun r => _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap (j ^ e) hje r
  have : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := hR j hj Q hQt
  have : IsDomain (Localization.AtPrime Q.asIdeal) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime Q.asIdeal) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  let g := _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing Q.asIdeal φ hφ
  have hgi : Function.Injective g := _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_injective Q.asIdeal φ hφ
  have hgR : ∀ r : R, ∃ o, g o = algebraMap R (FractionRing R) r := fun r =>
    ⟨algebraMap _ _ (algebraMap R _ r), by rw [_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap, hφR]⟩
  have hgR' : ∀ r : R, algebraMap R (FractionRing R) r ∈ g.range := fun r => (hgR r)
  have hxj : ∀ x ∈ I, algebraMap R (FractionRing R) x * (algebraMap R (FractionRing R) j)⁻¹ ∈ g.range :=
    fun x hx => RingHom.mem_range.2 ⟨algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j) (Localization.AtPrime Q.asIdeal)
      (⟨algebraMap R _ x * IsLocalization.Away.invSelf j, Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j),
      by rw [_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap]; show _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing j h0 (algebraMap R _ x * IsLocalization.Away.invSelf j) = _; rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_invSelf]⟩
  have hpw := _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.algebraMap_mul_inv_pow_mem I j g.range hgR' hxj
  have N1 : ∀ a' : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e), ∃ o, g o = φ' a' := by
    intro a'
    refine _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_mem_of_mem_blowupChart I' (j ^ e) hje g.range hgR' (fun y hy => ?_) a'.1 a'.2
    obtain ⟨n, c, hc, heq⟩ := (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureIdeal_iff _ y).1 (hicl hy)
    have hc' : ∀ m, ∃ o, g o = algebraMap R (FractionRing R) (c m) *
        ((algebraMap R (FractionRing R) j) ^ (e * m))⁻¹ := fun m =>
      hpw (e * m) (c m) (by rw [pow_mul]; exact hc m)
    choose β hβ using hc'
    set u := (algebraMap R (FractionRing R) j)⁻¹ with hu
    set aa := algebraMap R (FractionRing R) with haa
    have hβ' : ∀ m, g (β m) = aa (c m) * u ^ (e * m) := fun m => by rw [hβ, inv_pow]
    refine _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.exists_apply_eq_of_monic_root g hgi hgR (X ^ n + ∑ i : Fin n, C (β (n - i)) * X ^ (i : ℕ))
      (monic_X_pow_add (degree_sum_fin_lt _)) ?_
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [map_pow, ← inv_pow, ← hu, Fin.sum_univ_eq_sum_range (fun i => g (β (n - i)) * (aa y * u ^ e) ^ i) n]
    have key : (aa y * u ^ e) ^ n + ∑ i ∈ Finset.range n, g (β (n - i)) * (aa y * u ^ e) ^ i =
        aa (y ^ n + ∑ i ∈ Finset.range n, c (n - i) * y ^ i) * u ^ (e * n) := by
      rw [map_add, map_sum, add_mul, Finset.sum_mul]
      congr 1
      · rw [mul_pow, ← pow_mul, map_pow]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := (Finset.mem_range.1 hi).le
        rw [hβ', map_mul, map_pow, mul_pow, ← pow_mul,
          show e * n = e * (n - i) + e * i by rw [← mul_add, Nat.sub_add_cancel hi'], pow_add]
        ring
    rw [key, heq, map_zero, zero_mul]
  choose ψf hψf using N1
  let ψ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e) →+* Localization.AtPrime Q.asIdeal :=
    { toFun := ψf
      map_one' := hgi (by rw [hψf, map_one, map_one])
      map_mul' := fun a b => hgi (by rw [map_mul, hψf, hψf, hψf, map_mul])
      map_zero' := hgi (by rw [hψf, map_zero, map_zero])
      map_add' := fun a b => hgi (by rw [RingHom.map_add, hψf, hψf, hψf, RingHom.map_add]) }
  have hgψ : ∀ a', g (ψ a') = φ' a' := hψf
  have hψt : ψ (algebraMap R _ t) = algebraMap _ (Localization.AtPrime Q.asIdeal) (algebraMap R (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j) t) :=
    hgi (by rw [hgψ, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap, hφR, hφR'])
  let Q'' : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) := (maximalIdeal (Localization.AtPrime Q.asIdeal)).comap ψ
  have hQ'' : Q''.IsPrime := Ideal.comap_isPrime _ _
  have ht' : algebraMap R (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) t ∈ Q'' := by
    refine Ideal.mem_comap.2 ?_
    rw [hψt]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q.asIdeal _).2 hQt
  let Qs : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) := ⟨Q'', hQ''⟩
  have : IsRegularLocalRing (Localization.AtPrime Qs.asIdeal) := hR' (j ^ e) hjeI Qs ht'
  have : IsDomain (Localization.AtPrime Qs.asIdeal) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime Qs.asIdeal) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  let g' := _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing Qs.asIdeal φ' hφ'
  have hg'i : Function.Injective g' := _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_injective Qs.asIdeal φ' hφ'
  have hg'R : ∀ r : R, ∃ o, g' o = algebraMap R (FractionRing R) r := fun r =>
    ⟨algebraMap _ _ (algebraMap R _ r), by rw [_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap, hφR']⟩
  have hψu : ∀ s : Qs.asIdeal.primeCompl, IsUnit (ψ s) := fun s => by
    by_contra hu
    exact s.2 ((mem_maximalIdeal _).2 hu)
  let h : Localization.AtPrime Qs.asIdeal →+* Localization.AtPrime Q.asIdeal :=
    IsLocalization.lift (M := Qs.asIdeal.primeCompl) hψu
  have hhalg : ∀ a', h (algebraMap _ _ a') = ψ a' := fun a' => IsLocalization.lift_eq _ _
  have hgh : ∀ o', g (h o') = g' o' := fun o' => by
    have : g.comp h = g' := IsLocalization.ringHom_ext Qs.asIdeal.primeCompl (RingHom.ext fun a' => by
      show g (h (algebraMap _ _ a')) = g' (algebraMap _ _ a')
      rw [hhalg, hgψ, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap])
    exact RingHom.congr_fun this o'
  have hinj : Function.Injective h := fun a b hab => hg'i (by rw [← hgh, ← hgh, hab])
  have hmax : ∀ o' ∈ maximalIdeal (Localization.AtPrime Qs.asIdeal), h o' ∈ maximalIdeal (Localization.AtPrime Q.asIdeal) := by
    intro o' ho'
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at ho'
    have hle : Ideal.map (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) (Localization.AtPrime Qs.asIdeal)) Qs.asIdeal ≤
        (maximalIdeal (Localization.AtPrime Q.asIdeal)).comap h :=
      Ideal.map_le_iff_le_comap.2 fun q hq => Ideal.mem_comap.2 (Ideal.mem_comap.2 (by rw [hhalg]; exact hq))
    exact hle ho'
  have N2 : ∀ a : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j, ∃ o', g' o' = φ a := by
    intro a
    refine _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_mem_of_mem_blowupChart I j h0 g'.range (fun r => hg'R r) (fun x hx => ?_) a.1 a.2
    refine _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.exists_apply_eq_of_pow g' hg'i hg'R (e := e) (by omega) ⟨algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) (Localization.AtPrime Qs.asIdeal)
      (⟨algebraMap R _ (x ^ e) * IsLocalization.Away.invSelf (j ^ e),
        Algebra.subset_adjoin ⟨x ^ e, hpow x hx, rfl⟩⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap]
    show _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing (j ^ e) hje (algebraMap R _ (x ^ e) * IsLocalization.Away.invSelf (j ^ e)) = _
    rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.awayToFractionRing_invSelf, mul_pow, inv_pow, map_pow, map_pow]
  choose ρf hρf using N2
  let ρ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j →+* Localization.AtPrime Qs.asIdeal :=
    { toFun := ρf
      map_one' := hg'i ((hρf 1).trans ((map_one φ).trans (map_one g').symm))
      map_mul' := fun a b => hg'i ((hρf (a * b)).trans ((map_mul φ a b).trans
        ((congrArg₂ (· * ·) (hρf a) (hρf b)).symm.trans (map_mul g' _ _).symm)))
      map_zero' := hg'i ((hρf 0).trans ((map_zero φ).trans (map_zero g').symm))
      map_add' := fun a b => hg'i ((hρf (a + b)).trans ((map_add φ a b).trans
        ((congrArg₂ (· + ·) (hρf a) (hρf b)).symm.trans (map_add g' _ _).symm))) }
  have hhρ : ∀ a, h (ρ a) = algebraMap _ (Localization.AtPrime Q.asIdeal) a := fun a =>
    hgi (by rw [hgh, _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.atPrimeToFractionRing_algebraMap]; exact hρf a)
  have hρu : ∀ s : Q.asIdeal.primeCompl, IsUnit (ρ s) := fun s => by
    by_contra hu
    have h1 := hmax _ ((mem_maximalIdeal _).2 hu)
    rw [hhρ] at h1
    exact s.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q.asIdeal _).1 h1)
  let ρ' : Localization.AtPrime Q.asIdeal →+* Localization.AtPrime Qs.asIdeal :=
    IsLocalization.lift (M := Q.asIdeal.primeCompl) hρu
  have hsurj : ∀ o, h (ρ' o) = o := fun o => by
    have : h.comp ρ' = RingHom.id _ := IsLocalization.ringHom_ext Q.asIdeal.primeCompl (RingHom.ext fun a => by
      show h (ρ' (algebraMap _ _ a)) = algebraMap _ _ a
      rw [IsLocalization.lift_eq, hhρ])
    exact RingHom.congr_fun this o
  let eqv := RingEquiv.ofBijective h ⟨hinj, fun o => ⟨ρ' o, hsurj o⟩⟩
  have hS := _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isSimpleNormalCrossing_span_of_ringEquiv eqv _ (hS' (j ^ e) hjeI Qs ht')
  have het : eqv (algebraMap _ (Localization.AtPrime Qs.asIdeal) (algebraMap R (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I' (j ^ e)) t)) =
      algebraMap _ (Localization.AtPrime Q.asIdeal) (algebraMap R (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I j) t) := by
    show h _ = _
    rw [hhalg, hψt]
  rw [het] at hS
  exact hS

end

end Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.IntegralClosureComparison
