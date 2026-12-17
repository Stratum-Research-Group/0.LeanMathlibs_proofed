import Foliation.Curves.LocalToGlobal.LocalizationInField
import Foliation.Curves.LocalToGlobal.FlatBaseChangeSymbolicPowers
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra

universe u

section flat

theorem flat_of_essentiallyEtale {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (h : EssentiallyEtale A B) :
    Module.Flat A B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  have : Module.Flat A E := inferInstance
  have : Module.Flat E (Localization.AtPrime q) := IsLocalization.flat _ q.primeCompl
  have : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A E _
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

end flat

variable {L : Type u} [Field L]

section defs

variable (Ot : Subring L) {r : ℕ} (n : Fin r → Ot)

def contractedGeneratorIdeal {A : Subring L} (h : A ≤ Ot) (i : Fin r) : Ideal A :=
  (Ideal.span {n i}).comap (Subring.inclusion h)

theorem mem_contractedGeneratorIdeal {A : Subring L} (h : A ≤ Ot) (i : Fin r) (x : A) :
    x ∈ contractedGeneratorIdeal Ot n h i ↔ ∃ z ∈ Ot, (x : L) = n i * z := by
  unfold contractedGeneratorIdeal
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by rw [mul_comm]; exact (congrArg Subtype.val hc).symm⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨⟨z, hz⟩, Subtype.ext (by simp [e, mul_comm])⟩

end defs

structure IsKummerInertiaTower (K LI : Subfield L) (O OI Ot : Subring L) [Algebra O OI] {r : ℕ} (n : Fin r → Ot)
    (m : ℕ) : Prop where
  exponent_pos : 0 < m
  le_inertiaRing : O ≤ OI
  inertiaRing_le_overring : OI ≤ Ot
  algebraMap_coe : ∀ x : O, ((algebraMap O OI x : OI) : L) = x
  base_subset_field : ∀ x ∈ O, x ∈ K
  field_subset_inertiaField : ∀ x ∈ K, x ∈ LI
  field_subset_fracIn : ∀ x ∈ K, x ∈ fractionSet O
  mem_inertiaRing_iff : ∀ x : L, x ∈ OI ↔ x ∈ Ot ∧ x ∈ LI
  overring_inter_field_subset : ∀ x ∈ Ot, x ∈ K → x ∈ O
  span_generator_isPrime : ∀ i, (Ideal.span {n i}).IsPrime
  generator_ne_zero : ∀ i, n i ≠ 0
  generator_not_mem_span_other : ∀ i j, i ≠ j → n j ∉ Ideal.span {n i}
  generator_pow_mem : ∀ i, (n i : L) ^ m ∈ O
  descent_of_mem_localizationSet : ∀ (i : Fin r) (x : L), x ∈ LI → x ∈ localizationSet Ot (Ideal.span {n i}) →
    x ∈ localizationSet OI (contractedGeneratorIdeal Ot n inertiaRing_le_overring i)

namespace IsKummerInertiaTower

variable {K LI : Subfield L} {O OI Ot : Subring L} [Algebra O OI] {r : ℕ} {n : Fin r → Ot} {m : ℕ}
  (hC : IsKummerInertiaTower K LI O OI Ot n m)

include hC

def basePrime (i : Fin r) : Ideal O := contractedGeneratorIdeal Ot n (hC.le_inertiaRing.trans hC.inertiaRing_le_overring) i

def inertiaPrime (i : Fin r) : Ideal OI := contractedGeneratorIdeal Ot n hC.inertiaRing_le_overring i

def generatorPow (i : Fin r) : O := ⟨(n i : L) ^ m, hC.generator_pow_mem i⟩

theorem mem_basePrime (i : Fin r) (x : O) : x ∈ hC.basePrime i ↔ ∃ z ∈ Ot, (x : L) = n i * z :=
  mem_contractedGeneratorIdeal Ot n _ i x

theorem mem_inertiaPrime (i : Fin r) (x : OI) : x ∈ hC.inertiaPrime i ↔ ∃ z ∈ Ot, (x : L) = n i * z :=
  mem_contractedGeneratorIdeal Ot n _ i x

instance instIsPrimeBasePrime (i : Fin r) : (hC.basePrime i).IsPrime := by
  haveI := hC.span_generator_isPrime i; unfold basePrime contractedGeneratorIdeal; infer_instance

instance instIsPrimeInertiaPrime (i : Fin r) : (hC.inertiaPrime i).IsPrime := by
  haveI := hC.span_generator_isPrime i; unfold inertiaPrime contractedGeneratorIdeal; infer_instance

theorem generator_coe_ne_zero (i : Fin r) : (n i : L) ≠ 0 := fun h => hC.generator_ne_zero i (Subtype.ext h)

theorem generatorPow_ne_zero (i : Fin r) : hC.generatorPow i ≠ 0 := by
  intro h
  have : ((n i : L)) ^ m = 0 := congrArg Subtype.val h
  exact hC.generator_coe_ne_zero i (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hC.exponent_pos) |>.1 this)

theorem generatorPow_mem_basePrime (i : Fin r) : hC.generatorPow i ∈ hC.basePrime i := by
  rw [mem_basePrime]
  refine ⟨(n i : L) ^ (m - 1), Ot.pow_mem (n i).2 _, ?_⟩
  show (n i : L) ^ m = _
  rw [← pow_succ', Nat.sub_add_cancel hC.exponent_pos]

theorem mem_field_of_mem_base {x : L} (hx : x ∈ O) : x ∈ K := hC.base_subset_field x hx

theorem radical_span_generatorPow (i : Fin r) : (Ideal.span {hC.generatorPow i}).radical = hC.basePrime i := by
  apply le_antisymm
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).2
      ((Ideal.span_singleton_le_iff_mem _).2 (hC.generatorPow_mem_basePrime i))
  · intro x hx
    rw [mem_basePrime] at hx
    obtain ⟨z, hz, hxz⟩ := hx
    refine ⟨m, ?_⟩
    have hG0 : ((n i : L)) ^ m ≠ 0 := pow_ne_zero _ (hC.generator_coe_ne_zero i)
    have hzK : z ^ m ∈ K := by
      have : z ^ m = (x : L) ^ m / (n i : L) ^ m := by
        rw [hxz, mul_pow]; field_simp
      rw [this]
      exact K.div_mem (K.pow_mem (hC.mem_field_of_mem_base x.2) _) (hC.mem_field_of_mem_base (hC.generator_pow_mem i))
    have hzO : z ^ m ∈ O := hC.overring_inter_field_subset _ (Ot.pow_mem hz _) hzK
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨z ^ m, hzO⟩, Subtype.ext ?_⟩
    show z ^ m * (n i : L) ^ m = (x : L) ^ m
    rw [hxz, mul_pow, mul_comm]

theorem radical_span_generatorPow_inertiaRing (i : Fin r) :
    (Ideal.span {algebraMap O OI (hC.generatorPow i)}).radical = hC.inertiaPrime i := by
  apply le_antisymm
  · refine (Ideal.IsPrime.radical_le_iff inferInstance).2
      ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    rw [mem_inertiaPrime, hC.algebraMap_coe]
    exact (hC.mem_basePrime i _).1 (hC.generatorPow_mem_basePrime i)
  · intro x hx
    rw [mem_inertiaPrime] at hx
    obtain ⟨z, hz, hxz⟩ := hx
    refine ⟨m, ?_⟩
    have hzLI : z ^ m ∈ LI := by
      have h0 := pow_ne_zero m (hC.generator_coe_ne_zero i)
      have : z ^ m = (x : L) ^ m / (n i : L) ^ m := by
        rw [hxz, mul_pow]; field_simp
      rw [this]
      exact LI.div_mem (LI.pow_mem ((hC.mem_inertiaRing_iff _).1 x.2).2 _)
        (hC.field_subset_inertiaField _ (hC.mem_field_of_mem_base (hC.generator_pow_mem i)))
    have hzOI : z ^ m ∈ OI := (hC.mem_inertiaRing_iff _).2 ⟨Ot.pow_mem hz _, hzLI⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨z ^ m, hzOI⟩, Subtype.ext ?_⟩
    show z ^ m * ((algebraMap O OI (hC.generatorPow i) : OI) : L) = (x : L) ^ m
    rw [hC.algebraMap_coe, hxz, mul_pow, mul_comm]; rfl

theorem basePrime_ne {i j : Fin r} (hij : i ≠ j) : hC.basePrime i ≠ hC.basePrime j := by
  intro h
  have hGj : hC.generatorPow j ∈ hC.basePrime i := h ▸ hC.generatorPow_mem_basePrime j
  rw [mem_basePrime] at hGj
  obtain ⟨z, hz, hzj⟩ := hGj
  have := hC.span_generator_isPrime i
  have hpr : Prime (n i) := (Ideal.span_singleton_prime (hC.generator_ne_zero i)).1 inferInstance
  have hdvd : n i ∣ n j ^ m := ⟨⟨z, hz⟩, Subtype.ext (by simpa [generatorPow] using hzj)⟩
  have := hpr.dvd_of_dvd_pow hdvd
  exact hC.generator_not_mem_span_other i j hij (Ideal.mem_span_singleton.2 this)

theorem height_basePrime [IsNoetherianRing O] (i : Fin r) : (hC.basePrime i).height = 1 := by
  have hmin : hC.basePrime i ∈ (Ideal.span {hC.generatorPow i}).minimalPrimes := by
    refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 (hC.generatorPow_mem_basePrime i)⟩, ?_⟩
    rintro q ⟨hq, hGq⟩ _
    rw [← hC.radical_span_generatorPow i]
    exact (Ideal.IsPrime.radical_le_iff hq).2 hGq
  apply le_antisymm
  · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  · have hne : hC.basePrime i ≠ ⊥ := by
      intro h
      have := hC.generatorPow_mem_basePrime i
      rw [h, Ideal.mem_bot] at this
      exact hC.generatorPow_ne_zero i this
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hne

theorem eq_basePrime_of_height_eq_one [IsNoetherianRing O] (i : Fin r) (Q : Ideal O) [Q.IsPrime]
    (hQ : Q.height = 1) (hG : hC.generatorPow i ∈ Q) : Q = hC.basePrime i := by
  have hle : hC.basePrime i ≤ Q := by
    rw [← hC.radical_span_generatorPow i]
    exact (Ideal.IsPrime.radical_le_iff inferInstance).2 ((Ideal.span_singleton_le_iff_mem _).2 hG)
  have : (hC.basePrime i).FiniteHeight := by
    rw [Ideal.finiteHeight_iff_lt]; right; rw [hC.height_basePrime i]; exact ENat.one_lt_top
  exact (Ideal.eq_of_le_of_height_le (hC.basePrime i) hle (by rw [hQ, hC.height_basePrime i])).symm

theorem map_basePrime_eq_inertiaPrime (hRad : EssEtaleOverReducedIsReduced.{u}) (hEt : EssentiallyEtale O OI) (i : Fin r) :
    (hC.basePrime i).map (algebraMap O OI) = hC.inertiaPrime i := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_inertiaPrime, hC.algebraMap_coe]
    exact (hC.mem_basePrime i x).1 hx
  · rw [← hC.radical_span_generatorPow_inertiaRing i]
    have hr : ((hC.basePrime i).map (algebraMap O OI)).IsRadical := hRad O OI hEt _ inferInstance
    rw [← hr.radical]
    apply Ideal.radical_mono
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (hC.generatorPow_mem_basePrime i)

end IsKummerInertiaTower

section aux

def generatorMonomial {Ot : Subring L} {r : ℕ} (n : Fin r → Ot) (a : Fin r → ℤ) : L := ∏ i, (n i : L) ^ (a i)

theorem zpow_mem_subring_of_inv_mem (S : Subring L) {x : L} (h1 : x ∈ S) (h2 : x⁻¹ ∈ S) (k : ℤ) :
    x ^ k ∈ S := by
  cases k with
  | ofNat k => simpa using S.pow_mem h1 k
  | negSucc k => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem h2 _

theorem zpow_mem_subring_of_nonneg (S : Subring L) {x : L} (h1 : x ∈ S) {k : ℤ} (hk : 0 ≤ k) :
    x ^ k ∈ S := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  simpa using S.pow_mem h1 j

end aux

namespace IsKummerInertiaTower

variable {K LI : Subfield L} {O OI Ot : Subring L} [Algebra O OI] {r : ℕ} {n : Fin r → Ot} {m : ℕ}
  (hC : IsKummerInertiaTower K LI O OI Ot n m)

include hC

theorem base_le_overring : O ≤ Ot := hC.le_inertiaRing.trans hC.inertiaRing_le_overring

def generatorValuationRing (i : Fin r) : Subring L := @localizationSubring L _ Ot (Ideal.span {n i}) (hC.span_generator_isPrime i)

theorem mem_generatorValuationRing_of_mem_overring (i : Fin r) {x : L} (hx : x ∈ Ot) : x ∈ hC.generatorValuationRing i := by
  have := hC.span_generator_isPrime i; exact mem_localizationSubring_of_mem _ _ hx

theorem generator_mem_generatorValuationRing (i : Fin r) : (n i : L) ∈ hC.generatorValuationRing i := hC.mem_generatorValuationRing_of_mem_overring i (n i).2

theorem generator_inv_not_mem_generatorValuationRing (i : Fin r) : (n i : L)⁻¹ ∉ hC.generatorValuationRing i := by
  have := hC.span_generator_isPrime i; exact inv_uniformizer_not_mem_localizationSubring Ot (n i) (hC.generator_ne_zero i)

theorem other_generator_inv_mem_generatorValuationRing {i j : Fin r} (hij : j ≠ i) : (n j : L)⁻¹ ∈ hC.generatorValuationRing i := by
  have := hC.span_generator_isPrime i; exact inv_mem_localizationSubring Ot _ (hC.generator_not_mem_span_other i j hij.symm)

theorem mem_generatorValuationRing_of_mem_localizationSet (i : Fin r) {x : L} (hx : x ∈ localizationSet O (hC.basePrime i)) : x ∈ hC.generatorValuationRing i := by
  obtain ⟨a, s, hs, h⟩ := hx
  refine ⟨⟨a, hC.base_le_overring a.2⟩, ⟨s, hC.base_le_overring s.2⟩, fun h' => hs ?_, h⟩
  unfold basePrime contractedGeneratorIdeal; rw [Ideal.mem_comap]; exact h'

theorem mul_zpow_mem_generatorValuationRing_iff (i : Fin r) {x u : L} {k : ℤ} (hu : u ∈ hC.generatorValuationRing i) (hu' : u⁻¹ ∈ hC.generatorValuationRing i) (hu0 : u ≠ 0)
    (hx : x = (n i : L) ^ k * u) (c : ℤ) : x * (n i : L) ^ (-c) ∈ hC.generatorValuationRing i ↔ c ≤ k :=
  mul_zpow_neg_mem_subring_iff (hC.generatorValuationRing i) (hC.generator_mem_generatorValuationRing i) (hC.generator_coe_ne_zero i) (hC.generator_inv_not_mem_generatorValuationRing i) hu hu' hu0 hx c

theorem generator_pow_dvd_of_mul_zpow_mem (i : Fin r) {z : L} (hz : z ∈ Ot) (k : ℕ)
    (h : z * (n i : L) ^ (-(k : ℤ)) ∈ hC.generatorValuationRing i) : n i ^ k ∣ (⟨z, hz⟩ : Ot) := by
  obtain ⟨y, s, hs, hys⟩ := h
  have := hC.span_generator_isPrime i
  have hpr : Prime (n i) := (Ideal.span_singleton_prime (hC.generator_ne_zero i)).1 inferInstance
  have hns : ¬ n i ∣ s := fun h' => hs (Ideal.mem_span_singleton.2 h')
  have e : (⟨z, hz⟩ : Ot) * s = n i ^ k * y := by
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow]
    rw [← hys]
    have h0 : ((n i : L)) ^ k ≠ 0 := pow_ne_zero _ (hC.generator_coe_ne_zero i)
    rw [zpow_neg, zpow_natCast]; field_simp
  exact hpr.pow_dvd_of_dvd_mul_right k hns ⟨y, e⟩

theorem generatorMonomial_ne_zero (a : Fin r → ℤ) : generatorMonomial n a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.generator_coe_ne_zero i)

theorem generatorMonomial_eq_zpow_mul_unit (a : Fin r → ℤ) (i : Fin r) :
    ∃ u : L, u ∈ hC.generatorValuationRing i ∧ u⁻¹ ∈ hC.generatorValuationRing i ∧ u ≠ 0 ∧ generatorMonomial n a = (n i : L) ^ (a i) * u := by
  refine ⟨∏ j ∈ Finset.univ.erase i, (n j : L) ^ (a j), ?_, ?_, ?_, ?_⟩
  · refine Subring.prod_mem _ fun j hj => zpow_mem_subring_of_inv_mem _ ?_ ?_ _
    · exact hC.generator_mem_generatorValuationRing j |> fun _ => hC.mem_generatorValuationRing_of_mem_overring i (n j).2
    · exact hC.other_generator_inv_mem_generatorValuationRing (Finset.ne_of_mem_erase hj)
  · rw [← Finset.prod_inv_distrib]
    refine Subring.prod_mem _ fun j hj => ?_
    rw [← zpow_neg]
    exact zpow_mem_subring_of_inv_mem _ (hC.mem_generatorValuationRing_of_mem_overring i (n j).2)
      (hC.other_generator_inv_mem_generatorValuationRing (Finset.ne_of_mem_erase hj)) _
  · exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hC.generator_coe_ne_zero j)
  · exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

def divisorialSet (a : Fin r → ℤ) : Set L :=
  {f | f ∈ K ∧ (∀ i, f * (n i : L) ^ (-a i) ∈ hC.generatorValuationRing i) ∧
    ∀ Q : Ideal O, Q.IsPrime → Q.height = 1 → (∀ i, Q ≠ hC.basePrime i) → f ∈ localizationSet O Q}

theorem exists_uniformizer_basePrime [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (i : Fin r) :
    ∃ (t : O) (e : ℤ) (w : L), t ∈ hC.basePrime i ∧ (t : L) ≠ 0 ∧ 1 ≤ e ∧ w ∈ hC.generatorValuationRing i ∧ w⁻¹ ∈ hC.generatorValuationRing i ∧
      w ≠ 0 ∧ (t : L) = (n i : L) ^ e * w ∧
      (∀ x ∈ fractionSet O, x ≠ 0 → ∃ k : ℤ, x * (t : L) ^ (-k) ∈ localizationSet O (hC.basePrime i) ∧
        (x * (t : L) ^ (-k))⁻¹ ∈ localizationSet O (hC.basePrime i)) ∧
      (∀ y ∈ hC.basePrime i, (y : L) * (t : L)⁻¹ ∈ localizationSet O (hC.basePrime i)) := by
  obtain ⟨ha, -⟩ := hK L O
  obtain ⟨t, htp, ht0, hdec⟩ := ha (hC.basePrime i) inferInstance (hC.height_basePrime i)
  have ht0' : (t : L) ≠ 0 := fun h => ht0 (Subtype.ext h)
  let W := localizationSubring O (hC.basePrime i)
  have htW : (t : L) ∈ W := mem_localizationSubring_of_mem _ _ t.2
  have hy : ∀ y ∈ hC.basePrime i, (y : L) * (t : L)⁻¹ ∈ localizationSet O (hC.basePrime i) := by
    intro y hyp
    by_cases hy0 : (y : L) = 0
    · rw [hy0, zero_mul]; exact W.zero_mem
    obtain ⟨k, h1, h2⟩ := hdec y ⟨y, 1, one_ne_zero, by simp⟩ hy0
    by_cases hk : 1 ≤ k
    · have e : (y : L) * (t : L)⁻¹ = ((y : L) * (t : L) ^ (-k)) * (t : L) ^ (k - 1) := by
        rw [mul_assoc, ← zpow_add₀ ht0', show -k + (k - 1) = -1 by ring, zpow_neg_one]
      rw [e]; exact W.mul_mem h1 (zpow_mem_subring_of_nonneg W htW (by omega))
    · exfalso
      have hyW : (y : L)⁻¹ ∈ W := by
        have e : (y : L)⁻¹ = ((y : L) * (t : L) ^ (-k))⁻¹ * (t : L) ^ (-k) := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ ht0'), mul_one]
        rw [e]; exact W.mul_mem h2 (zpow_mem_subring_of_nonneg W htW (by omega))
      obtain ⟨a, s, hs, has⟩ := hyW
      apply hs
      have e1 : (s : L) = y * a := by rw [← has]; field_simp
      have e2 : s = y * a := Subtype.ext (by simpa using e1)
      rw [e2]; exact Ideal.mul_mem_right _ _ hyp
  have := hC.span_generator_isPrime i
  obtain ⟨e, w, hw1, hw2, hw0, hte⟩ := exists_zpow_mul_unit_localizationSubring Ot (n i) (hC.generator_ne_zero i) (x := (t : L))
    ⟨⟨t, hC.base_le_overring t.2⟩, 1, one_ne_zero, by simp⟩ ht0'
  have he : 1 ≤ e := by
    obtain ⟨z, hz, htz⟩ := (hC.mem_basePrime i t).1 htp
    have hmem : (t : L) * (n i : L) ^ (-(1 : ℤ)) ∈ hC.generatorValuationRing i := by
      rw [htz, zpow_neg_one, mul_comm (n i : L) z, mul_assoc, mul_inv_cancel₀ (hC.generator_coe_ne_zero i),
        mul_one]
      exact hC.mem_generatorValuationRing_of_mem_overring i hz
    exact (hC.mul_zpow_mem_generatorValuationRing_iff i hw1 hw2 hw0 hte 1).1 hmem
  exact ⟨t, e, w, htp, ht0', he, hw1, hw2, hw0, hte, hdec, hy⟩

theorem mem_localizationSet_basePrime_of_mem_generatorValuationRing [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (i : Fin r) {f : L} (hfK : f ∈ K) (hfV : f ∈ hC.generatorValuationRing i) :
    f ∈ localizationSet O (hC.basePrime i) := by
  obtain ⟨t, e, w, -, ht0, he, hw1, hw2, hw0, hte, hdec, -⟩ := hC.exists_uniformizer_basePrime hK i
  let W := localizationSubring O (hC.basePrime i)
  by_cases hf0 : f = 0
  · rw [hf0]; exact W.zero_mem
  obtain ⟨k, h1, h2⟩ := hdec f (hC.field_subset_fracIn f hfK) hf0
  have hu0 : f * (t : L) ^ (-k) ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero _ ht0)
  have hf : f = (n i : L) ^ (e * k) * (w ^ k * (f * (t : L) ^ (-k))) := by
    calc f = (t : L) ^ k * (f * (t : L) ^ (-k)) := by
          rw [mul_left_comm, ← zpow_add₀ ht0]; simp
      _ = ((n i : L) ^ e * w) ^ k * (f * (t : L) ^ (-k)) := by rw [← hte]
      _ = _ := by rw [mul_zpow, ← zpow_mul, mul_assoc]
  have hV1 : w ^ k * (f * (t : L) ^ (-k)) ∈ hC.generatorValuationRing i :=
    (hC.generatorValuationRing i).mul_mem (zpow_mem_subring_of_inv_mem _ hw1 hw2 k) (hC.mem_generatorValuationRing_of_mem_localizationSet i h1)
  have hV2 : (w ^ k * (f * (t : L) ^ (-k)))⁻¹ ∈ hC.generatorValuationRing i := by
    rw [mul_inv, ← zpow_neg]
    exact (hC.generatorValuationRing i).mul_mem (zpow_mem_subring_of_inv_mem _ hw1 hw2 _) (hC.mem_generatorValuationRing_of_mem_localizationSet i h2)
  have hek := (hC.mul_zpow_mem_generatorValuationRing_iff i hV1 hV2 (mul_ne_zero (zpow_ne_zero _ hw0) hu0) hf 0).1
    (by simpa using hfV)
  have hk : 0 ≤ k := by
    by_contra hk; push Not at hk; nlinarith
  have e : f = (f * (t : L) ^ (-k)) * (t : L) ^ k := by
    rw [mul_assoc, ← zpow_add₀ ht0]; simp
  rw [e]
  exact W.mul_mem h1 (zpow_mem_subring_of_nonneg W (mem_localizationSubring_of_mem _ _ t.2) hk)

theorem mem_base_of_mem_divisorialSet [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) {a : Fin r → ℤ} (ha : ∀ i, 0 ≤ a i) {f : L} (hf : f ∈ hC.divisorialSet a) :
    f ∈ O := by
  obtain ⟨hfK, hfV, hfP⟩ := hf
  obtain ⟨-, hb⟩ := hK L O
  apply hb f (hC.field_subset_fracIn f hfK)
  intro Q hQ hQh
  by_cases h : ∃ i, Q = hC.basePrime i
  · obtain ⟨i, rfl⟩ := h
    apply hC.mem_localizationSet_basePrime_of_mem_generatorValuationRing hK i hfK
    have e : f = (f * (n i : L) ^ (-a i)) * (n i : L) ^ (a i) := by
      rw [mul_assoc, ← zpow_add₀ (hC.generator_coe_ne_zero i)]; simp
    rw [e]
    exact (hC.generatorValuationRing i).mul_mem (hfV i) (zpow_mem_subring_of_nonneg _ (hC.generator_mem_generatorValuationRing i) (ha i))
  · push Not at h; exact hfP Q hQ hQh h

theorem exists_eq_monomial_mul_of_mem_divisorialSet [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (a : Fin r → ℕ) {f : L} (hf : f ∈ hC.divisorialSet (fun i => (a i : ℤ))) :
    ∃ g ∈ Ot, f = (∏ i, (n i : L) ^ (a i)) * g := by
  classical
  have hfO : f ∈ Ot := hC.base_le_overring (hC.mem_base_of_mem_divisorialSet hK (fun i => Int.natCast_nonneg _) hf)
  let F : Ot := ⟨f, hfO⟩
  have hdi : ∀ i, n i ^ (a i) ∣ F := fun i => hC.generator_pow_dvd_of_mul_zpow_mem i hfO (a i) (hf.2.1 i)
  have hprime : ∀ i, Prime (n i) := fun i => by
    have := hC.span_generator_isPrime i; exact (Ideal.span_singleton_prime (hC.generator_ne_zero i)).1 inferInstance
  have key : ∀ s : Finset (Fin r), ∏ i ∈ s, n i ^ (a i) ∣ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨h, hh⟩ := ih
      have hnd : ¬ n j ∣ ∏ i ∈ s, n i ^ (a i) := by
        intro hd
        obtain ⟨i, hi, hdi'⟩ := ((hprime j).dvd_finsetProd_iff _).1 hd
        have hji : n j ∣ n i := (hprime j).dvd_of_dvd_pow hdi'
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        exact hC.generator_not_mem_span_other j i (Ne.symm hij) (Ideal.mem_span_singleton.2 hji)
      have : n j ^ (a j) ∣ (∏ i ∈ s, n i ^ (a i)) * h := hh ▸ hdi j
      obtain ⟨h', hh'⟩ := (hprime j).pow_dvd_of_dvd_mul_left (a j) hnd this
      refine ⟨h', ?_⟩
      rw [Finset.prod_insert hj, hh, hh']; ring
  obtain ⟨g, hg⟩ := key Finset.univ
  refine ⟨g, g.2, ?_⟩
  have := congrArg Subtype.val hg
  simpa using this

end IsKummerInertiaTower

section ideal

def subringConductorIdeal (A S : Subring L) (hAS : A ≤ S) (y : L) : Ideal A where
  carrier := {z | (z : L) * y ∈ S}
  add_mem' := by
    intro a b ha hb
    show ((a + b : A) : L) * y ∈ S
    rw [Subring.coe_add, add_mul]; exact S.add_mem ha hb
  zero_mem' := by
    show ((0 : A) : L) * y ∈ S
    rw [Subring.coe_zero, zero_mul]; exact S.zero_mem
  smul_mem' := by
    intro c z hz
    show ((c • z : A) : L) * y ∈ S
    rw [smul_eq_mul, Subring.coe_mul, mul_assoc]; exact S.mul_mem (hAS c.2) hz

theorem mem_subringConductorIdeal {A S : Subring L} {hAS : A ≤ S} {y : L} {z : A} :
    z ∈ subringConductorIdeal A S hAS y ↔ (z : L) * y ∈ S := Iff.rfl

end ideal

theorem generatorMonomial_natCast {Ot : Subring L} {r : ℕ} (n : Fin r → Ot) (a : Fin r → ℕ) :
    generatorMonomial n (fun i => (a i : ℤ)) = ∏ i, (n i : L) ^ (a i) := by
  simp [generatorMonomial]

namespace IsKummerInertiaTower

variable {K LI : Subfield L} {O OI Ot : Subring L} [Algebra O OI] {r : ℕ} {n : Fin r → Ot} {m : ℕ}
  (hC : IsKummerInertiaTower K LI O OI Ot n m)

include hC

theorem base_le_generatorValuationRing (i : Fin r) : O ≤ hC.generatorValuationRing i := fun _ hx => hC.mem_generatorValuationRing_of_mem_overring i (hC.base_le_overring hx)

theorem inertiaRing_le_generatorValuationRing (i : Fin r) : OI ≤ hC.generatorValuationRing i := fun _ hx => hC.mem_generatorValuationRing_of_mem_overring i (hC.inertiaRing_le_overring hx)

theorem inv_mem_generatorValuationRing_of_not_mem_inertiaPrime (i : Fin r) {s : OI} (hs : s ∉ hC.inertiaPrime i) : (s : L)⁻¹ ∈ hC.generatorValuationRing i := by
  have := hC.span_generator_isPrime i
  have hs' : (⟨s, hC.inertiaRing_le_overring s.2⟩ : Ot) ∉ Ideal.span {n i} := fun h => hs (by
    unfold inertiaPrime contractedGeneratorIdeal; rw [Ideal.mem_comap]; exact h)
  exact inv_mem_localizationSubring Ot _ hs'

theorem inv_mem_generatorValuationRing_of_not_mem_basePrime (i : Fin r) {s : O} (hs : s ∉ hC.basePrime i) : (s : L)⁻¹ ∈ hC.generatorValuationRing i :=
  hC.mem_generatorValuationRing_of_mem_localizationSet i (inv_mem_localizationSubring O _ hs)

def IsUniformizerData (i : Fin r) (t : O) (e : ℤ) (w : L) : Prop :=
  t ∈ hC.basePrime i ∧ (t : L) ≠ 0 ∧ 1 ≤ e ∧ w ∈ hC.generatorValuationRing i ∧ w⁻¹ ∈ hC.generatorValuationRing i ∧ w ≠ 0 ∧
    (t : L) = (n i : L) ^ e * w ∧ (∀ y ∈ hC.basePrime i, (y : L) * (t : L)⁻¹ ∈ localizationSet O (hC.basePrime i))

theorem exists_isUniformizerData [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (i : Fin r) : ∃ t e w, hC.IsUniformizerData i t e w := by
  obtain ⟨t, e, w, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := hC.exists_uniformizer_basePrime hK i
  exact ⟨t, e, w, h1, h2, h3, h4, h5, h6, h7, h9⟩

theorem ramificationIndex_dvd_of_generatorMonomial_mem (hRad : EssEtaleOverReducedIsReduced.{u}) (hEt : EssentiallyEtale O OI) [IsNoetherianRing Ot]
    (a : Fin r → ℕ) (hna : generatorMonomial n (fun i => (a i : ℤ)) ∈ LI) (i : Fin r) {t : O} {e : ℤ} {w : L}
    (hU : hC.IsUniformizerData i t e w) :
    ∃ q : ℕ, (a i : ℤ) = e * q ∧ ∃ s y : OI, s ∉ hC.inertiaPrime i ∧
      (s : L) * generatorMonomial n (fun i => (a i : ℤ)) = y * (t : L) ^ q := by
  obtain ⟨htp, ht0, he, hw1, hw2, hw0, hte, hpp⟩ := hU
  obtain ⟨u, hu1, hu2, hu0, hnau⟩ := hC.generatorMonomial_eq_zpow_mul_unit (fun i => (a i : ℤ)) i
  set A : ℤ := (a i : ℤ)
  set q : ℤ := A / e
  set rr : ℤ := A % e
  have he0 : e ≠ 0 := by omega
  have hAq : A = e * q + rr := (Int.mul_ediv_add_emod A e).symm
  have hrr0 : 0 ≤ rr := Int.emod_nonneg _ he0
  have hrre : rr < e := Int.emod_lt_of_pos _ (by omega)

  set x : L := generatorMonomial n (fun i => (a i : ℤ)) * (t : L) ^ (-q)
  set U : L := u * w ^ (-q)
  have hU1 : U ∈ hC.generatorValuationRing i := (hC.generatorValuationRing i).mul_mem hu1 (zpow_mem_subring_of_inv_mem _ hw1 hw2 _)
  have hU2 : U⁻¹ ∈ hC.generatorValuationRing i := by
    rw [mul_inv, ← zpow_neg]; exact (hC.generatorValuationRing i).mul_mem hu2 (zpow_mem_subring_of_inv_mem _ hw1 hw2 _)
  have hU0 : U ≠ 0 := mul_ne_zero hu0 (zpow_ne_zero _ hw0)
  have hn0 := hC.generator_coe_ne_zero i
  have hxU : x = (n i : L) ^ rr * U := by
    simp only [x, U]
    rw [hnau, hte, mul_zpow, ← zpow_mul]
    rw [hAq, zpow_add₀ hn0, mul_neg, zpow_neg]
    have h := zpow_ne_zero (e * q) hn0
    field_simp
  have hxLI : x ∈ LI := LI.mul_mem hna (LI.zpow_mem
    (hC.field_subset_inertiaField _ (hC.mem_field_of_mem_base t.2)) _)
  have hxV : x ∈ hC.generatorValuationRing i := by
    have := (hC.mul_zpow_mem_generatorValuationRing_iff i hU1 hU2 hU0 hxU 0).2 hrr0
    simpa using this
  obtain ⟨y, s, hs, hxs⟩ := hC.descent_of_mem_localizationSet i x hxLI hxV
  have hs1 := hC.inv_mem_generatorValuationRing_of_not_mem_inertiaPrime i hs
  have hs0 : (s : L) ≠ 0 := by
    intro h; apply hs; rw [show s = 0 from Subtype.ext h]; exact Ideal.zero_mem _

  have hrr : rr = 0 := by
    by_contra hne
    have hrr1 : 1 ≤ rr := by omega
    have hyU : (y : L) = (n i : L) ^ rr * (U * s) := by rw [← hxs, hxU]; ring
    have hUs1 : U * s ∈ hC.generatorValuationRing i := (hC.generatorValuationRing i).mul_mem hU1 (hC.inertiaRing_le_generatorValuationRing i s.2)
    have hUs2 : (U * s)⁻¹ ∈ hC.generatorValuationRing i := by rw [mul_inv]; exact (hC.generatorValuationRing i).mul_mem hU2 hs1
    have hUs0 : U * (s : L) ≠ 0 := mul_ne_zero hU0 hs0

    have hy1 : (y : L) * (n i : L) ^ (-((1 : ℕ) : ℤ)) ∈ hC.generatorValuationRing i := by
      have := (hC.mul_zpow_mem_generatorValuationRing_iff i hUs1 hUs2 hUs0 hyU 1).2 hrr1
      simpa using this
    obtain ⟨z, hz⟩ := hC.generator_pow_dvd_of_mul_zpow_mem i (hC.inertiaRing_le_overring y.2) 1 hy1
    have hyP : y ∈ hC.inertiaPrime i := by
      rw [mem_inertiaPrime]; refine ⟨z, z.2, ?_⟩
      have := congrArg Subtype.val hz; simpa using this
    rw [← hC.map_basePrime_eq_inertiaPrime hRad hEt i] at hyP

    have hJ : (hC.basePrime i).map (algebraMap O OI) ≤ subringConductorIdeal OI (hC.generatorValuationRing i) (hC.inertiaRing_le_generatorValuationRing i) (t : L)⁻¹ := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, mem_subringConductorIdeal, hC.algebraMap_coe]
      exact hC.mem_generatorValuationRing_of_mem_localizationSet i (hpp p hp)
    have hyt : (y : L) * (t : L)⁻¹ ∈ hC.generatorValuationRing i := hJ hyP
    have hye : (y : L) * (n i : L) ^ (-e) ∈ hC.generatorValuationRing i := by
      have : (y : L) * (n i : L) ^ (-e) = (y : L) * (t : L)⁻¹ * w := by
        rw [hte, mul_inv, zpow_neg]; field_simp
      rw [this]; exact (hC.generatorValuationRing i).mul_mem hyt hw1
    have := (hC.mul_zpow_mem_generatorValuationRing_iff i hUs1 hUs2 hUs0 hyU e).1 hye
    omega
  have hq0 : 0 ≤ q := by
    have hA : 0 ≤ A := Int.natCast_nonneg _
    nlinarith
  refine ⟨q.toNat, ?_, s, y, hs, ?_⟩
  · rw [Int.toNat_of_nonneg hq0]; omega
  · have ht' : (t : L) ^ q.toNat = (t : L) ^ q := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hq0]
    rw [ht', ← hxs]
    simp only [x]
    have h := zpow_ne_zero q ht0
    rw [zpow_neg]; field_simp

theorem mul_zpow_mem_generatorValuationRing_of_mem_symbolicPower (i : Fin r) {t : O} {e : ℤ} {w : L} (hU : hC.IsUniformizerData i t e w) (q : ℕ)
    {x : O} (hx : x ∈ symbolicPower (hC.basePrime i) q) : (x : L) * (n i : L) ^ (-(e * q)) ∈ hC.generatorValuationRing i := by
  obtain ⟨htp, ht0, he, hw1, hw2, hw0, hte, hpp⟩ := hU
  let J : ℤ → Ideal O := fun c => subringConductorIdeal O (hC.generatorValuationRing i) (hC.base_le_generatorValuationRing i) ((n i : L) ^ (-c))
  have hn0 := hC.generator_coe_ne_zero i
  have hJ1 : hC.basePrime i ≤ J e := by
    intro z hz
    show (z : L) * (n i : L) ^ (-e) ∈ hC.generatorValuationRing i
    have : (z : L) * (n i : L) ^ (-e) = (z : L) * (t : L)⁻¹ * w := by
      rw [hte, mul_inv, zpow_neg]; field_simp
    rw [this]; exact (hC.generatorValuationRing i).mul_mem (hC.mem_generatorValuationRing_of_mem_localizationSet i (hpp z hz)) hw1
  have hJm : ∀ c d, J c * J d ≤ J (c + d) := by
    intro c d
    rw [Ideal.mul_le]
    intro y hy z hz
    show ((y * z : O) : L) * (n i : L) ^ (-(c + d)) ∈ hC.generatorValuationRing i
    have : ((y * z : O) : L) * (n i : L) ^ (-(c + d)) =
        ((y : L) * (n i : L) ^ (-c)) * ((z : L) * (n i : L) ^ (-d)) := by
      rw [Subring.coe_mul, neg_add, zpow_add₀ hn0]; ring
    rw [this]; exact (hC.generatorValuationRing i).mul_mem hy hz
  have hpow : ∀ j : ℕ, hC.basePrime i ^ j ≤ J (e * j) := by
    intro j
    induction j with
    | zero =>
      intro z _
      show (z : L) * (n i : L) ^ (-(e * ((0 : ℕ) : ℤ))) ∈ hC.generatorValuationRing i
      simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]
      exact hC.base_le_generatorValuationRing i z.2
    | succ j ih =>
      rw [pow_succ]
      refine le_trans (Ideal.mul_mono ih hJ1) (le_trans (hJm _ _) ?_)
      rw [show e * ((j + 1 : ℕ) : ℤ) = e * j + e by push_cast; ring]
  rw [mem_symbolicPower_iff] at hx
  obtain ⟨s, hs, hsx⟩ := hx
  have h1 : ((s * x : O) : L) * (n i : L) ^ (-(e * q)) ∈ hC.generatorValuationRing i := hpow q hsx
  have h2 := hC.inv_mem_generatorValuationRing_of_not_mem_basePrime i hs
  have hs0 : (s : L) ≠ 0 := by
    intro h; apply hs; rw [show s = 0 from Subtype.ext h]; exact Ideal.zero_mem _
  have : (x : L) * (n i : L) ^ (-(e * q)) =
      ((s * x : O) : L) * (n i : L) ^ (-(e * q)) * (s : L)⁻¹ := by
    rw [Subring.coe_mul]; field_simp
  rw [this]; exact (hC.generatorValuationRing i).mul_mem h1 h2

theorem mul_mem_divisorialSet {a : Fin r → ℤ} {c : L} (hc : c ∈ O) {f : L} (hf : f ∈ hC.divisorialSet a) :
    c * f ∈ hC.divisorialSet a := by
  obtain ⟨hfK, hfV, hfP⟩ := hf
  refine ⟨K.mul_mem (hC.mem_field_of_mem_base hc) hfK, fun i => ?_, fun Q hQ hQh hne => ?_⟩
  · rw [mul_assoc]; exact (hC.generatorValuationRing i).mul_mem (hC.base_le_generatorValuationRing i hc) (hfV i)
  · have := hfP Q hQ hQh hne
    exact (localizationSubring O Q).mul_mem (mem_localizationSubring_of_mem _ _ hc) this

end IsKummerInertiaTower

namespace IsKummerInertiaTower

variable {K LI : Subfield L} {O OI Ot : Subring L} [Algebra O OI] {r : ℕ} {n : Fin r → Ot} {m : ℕ}
  (hC : IsKummerInertiaTower K LI O OI Ot n m)

include hC

theorem inv_coe_mem_of_isUnit {A : Subring L} {v : A} (hv : IsUnit v) : (v : L)⁻¹ ∈ A := by
  obtain ⟨v', rfl⟩ := hv
  have h : ((v' : A) : L) * (((v'⁻¹ : Aˣ) : A) : L) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  rw [inv_eq_of_mul_eq_one_right h]; exact ((v'⁻¹ : Aˣ) : A).2

theorem exists_divisorialSet_eq_span_of_nonneg [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (hRad : EssEtaleOverReducedIsReduced.{u}) (hEt : EssentiallyEtale O OI)
    (a : Fin r → ℕ) (hna : generatorMonomial n (fun i => (a i : ℤ)) ∈ LI) :
    ∃ f ∈ hC.divisorialSet (fun i => (a i : ℤ)), (∀ x, x ∈ hC.divisorialSet (fun i => (a i : ℤ)) ↔ ∃ c ∈ O, x = c * f) ∧
      ∃ v : L, v ≠ 0 ∧ v ∈ OI ∧ v⁻¹ ∈ OI ∧ f = v * generatorMonomial n (fun i => (a i : ℤ)) := by
  classical
  have : Module.Flat O OI := flat_of_essentiallyEtale hEt
  have : IsLocalRing OI := Local.Uniformization.isLocalRing_of_essentiallyEtale hEt
  choose t e w hU using fun i => hC.exists_isUniformizerData hK i
  choose q hq s y hs hsy using fun i => hC.ramificationIndex_dvd_of_generatorMonomial_mem hRad hEt a hna i (hU i)
  set aZ : Fin r → ℤ := fun i => (a i : ℤ) with haZ
  set na := generatorMonomial n aZ with hnadef
  have hnaOt : na ∈ Ot := by
    rw [hnadef, haZ, generatorMonomial_natCast]; exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (n i).2 _
  have hnaOI : na ∈ OI := (hC.mem_inertiaRing_iff _).2 ⟨hnaOt, hna⟩
  let na' : OI := ⟨na, hnaOI⟩
  let D : Ideal O := Finset.univ.inf fun i => symbolicPower (hC.basePrime i) (q i)
  have hD : ∀ x ∈ D, (x : L) ∈ hC.divisorialSet aZ := by
    intro x hx
    rw [Submodule.mem_finsetInf] at hx
    refine ⟨hC.mem_field_of_mem_base x.2, fun i => ?_, fun Q hQ _ _ => ?_⟩
    · have := hC.mul_zpow_mem_generatorValuationRing_of_mem_symbolicPower i (hU i) (q i) (hx i (Finset.mem_univ i))
      rwa [← hq i] at this
    · exact @mem_localizationSubring_of_mem L _ O Q hQ _ x.2
  have htP : ∀ i, algebraMap O OI (t i) ∈ hC.inertiaPrime i := fun i => by
    rw [mem_inertiaPrime, hC.algebraMap_coe]; exact (hC.mem_basePrime i _).1 (hU i).1
  have hmap : na' ∈ D.map (algebraMap O OI) := by
    rw [map_finset_inf_of_flat, Submodule.mem_finsetInf]
    intro i _
    have : ((hC.basePrime i).map (algebraMap O OI)).IsPrime := by
      rw [hC.map_basePrime_eq_inertiaPrime hRad hEt i]; infer_instance
    rw [symbolicPower_map_of_flat, mem_symbolicPower_iff, hC.map_basePrime_eq_inertiaPrime hRad hEt i]
    refine ⟨s i, hs i, ?_⟩
    have e1 : s i * na' = y i * (algebraMap O OI (t i)) ^ (q i) := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_pow, hC.algebraMap_coe]
      exact hsy i
    rw [e1]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (htP i) _)
  have hg : ∀ x ∈ hC.divisorialSet aZ, ∃ g ∈ OI, x = na * g := by
    intro x hx
    obtain ⟨g, hgOt, hxg⟩ := hC.exists_eq_monomial_mul_of_mem_divisorialSet hK a hx
    rw [← generatorMonomial_natCast] at hxg
    refine ⟨g, (hC.mem_inertiaRing_iff g).2 ⟨hgOt, ?_⟩, hxg⟩
    have h0 : na ≠ 0 := hC.generatorMonomial_ne_zero aZ
    have : g = x / na := by rw [hxg]; exact (mul_div_cancel_left₀ g h0).symm
    rw [this]; exact LI.div_mem (hC.field_subset_inertiaField _ hx.1) hna
  have hex : ∃ d ∈ D, ∃ v : OI, IsUnit v ∧ (d : L) = na * v := by
    by_contra H
    push Not at H
    have hle : D.map (algebraMap O OI) ≤ Ideal.span {na'} * IsLocalRing.maximalIdeal OI := by
      rw [Ideal.map_le_iff_le_comap]
      intro d hd
      rw [Ideal.mem_comap, Ideal.mem_span_singleton_mul]
      obtain ⟨g, hgOI, hdg⟩ := hg d (hD d hd)
      refine ⟨⟨g, hgOI⟩, ?_, ?_⟩
      · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu; exact H d hd ⟨g, hgOI⟩ hu hdg
      · apply Subtype.ext
        rw [hC.algebraMap_coe, hdg]; rfl
    have h1 := hle hmap
    rw [Ideal.mem_span_singleton_mul] at h1
    obtain ⟨z, hz, hz'⟩ := h1
    have hz1 : z = 1 := by
      have h2 : na * (z : L) = na * 1 := by
        have := congrArg Subtype.val hz'; rw [mul_one]; exact this
      exact Subtype.ext ((mul_left_cancel₀ (hC.generatorMonomial_ne_zero aZ) h2).trans rfl)
    rw [hz1] at hz
    exact (IsLocalRing.maximalIdeal.isMaximal OI).ne_top ((Ideal.eq_top_iff_one _).2 hz)
  obtain ⟨d, hdD, v, hv, hdv⟩ := hex
  have hvinv := hC.inv_coe_mem_of_isUnit hv
  have hv0 : (v : L) ≠ 0 := by
    intro h; apply not_isUnit_zero (M₀ := OI); rw [show v = 0 from Subtype.ext h] at hv; exact hv
  refine ⟨d, hD d hdD, fun x => ⟨fun hx => ?_, ?_⟩, (v : L), hv0, v.2, hvinv, by rw [hdv, mul_comm]⟩
  · obtain ⟨g, hgOI, hxg⟩ := hg x hx
    have h0 : na ≠ 0 := hC.generatorMonomial_ne_zero aZ
    refine ⟨g * (v : L)⁻¹, ?_, ?_⟩
    · apply hC.overring_inter_field_subset _ (Ot.mul_mem (hC.inertiaRing_le_overring hgOI) (hC.inertiaRing_le_overring hvinv))
      have e1 : g * (v : L)⁻¹ = x / d := by rw [hxg, hdv]; field_simp
      rw [e1]; exact K.div_mem hx.1 (hC.mem_field_of_mem_base d.2)
    · rw [hdv, hxg]; field_simp
  · rintro ⟨c, hc, rfl⟩; exact hC.mul_mem_divisorialSet hc (hD d hdD)

theorem exists_generatorMonomial_not_mem_other_prime [IsNoetherianRing O] (N : ℕ) (Q : Ideal O) [Q.IsPrime] (hQh : Q.height = 1)
    (hne : ∀ i, Q ≠ hC.basePrime i) :
    ∃ g : O, (g : L) = generatorMonomial n (fun _ => ((m * N : ℕ) : ℤ)) ∧ g ∉ Q := by
  classical
  refine ⟨∏ i, hC.generatorPow i ^ N, ?_, ?_⟩
  · simp only [generatorMonomial, generatorPow]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
  · intro h
    rw [Ideal.IsPrime.prod_mem_iff] at h
    obtain ⟨i, -, hi⟩ := h
    have hGi : hC.generatorPow i ∈ Q := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · rw [hN, pow_zero] at hi; exact absurd ((Ideal.eq_top_iff_one _).2 hi) Ideal.IsPrime.ne_top'
      · exact Ideal.IsPrime.mem_of_pow_mem inferInstance N hi
    exact hne i (hC.eq_basePrime_of_height_eq_one i Q hQh hGi)

theorem mem_divisorialSet_iff_shift [IsNoetherianRing O] (a : Fin r → ℤ) (N : ℕ) (f : L) :
    f ∈ hC.divisorialSet a ↔
      generatorMonomial n (fun _ => ((m * N : ℕ) : ℤ)) * f ∈ hC.divisorialSet (fun i => a i + ((m * N : ℕ) : ℤ)) := by
  set c : ℤ := ((m * N : ℕ) : ℤ)
  set g := generatorMonomial n (fun _ => c) with hgdef
  have hg0 : g ≠ 0 := hC.generatorMonomial_ne_zero _
  have hgO : g ∈ O := by
    rw [hgdef]
    refine Subring.prod_mem _ fun i _ => ?_
    rw [show c = ((m * N : ℕ) : ℤ) from rfl, zpow_natCast, pow_mul]
    exact O.pow_mem (hC.generator_pow_mem i) _
  have hgK : g ∈ K := hC.mem_field_of_mem_base hgO
  constructor
  · rintro ⟨hfK, hfV, hfP⟩
    refine ⟨K.mul_mem hgK hfK, fun i => ?_, fun Q hQ hQh hne => ?_⟩
    · obtain ⟨u, hu1, -, -, hgu⟩ := hC.generatorMonomial_eq_zpow_mul_unit (fun _ => c) i
      have : g * f * (n i : L) ^ (-(a i + c)) = f * (n i : L) ^ (-a i) * u := by
        rw [hgdef, hgu, neg_add, zpow_add₀ (hC.generator_coe_ne_zero i)]
        have := zpow_ne_zero c (hC.generator_coe_ne_zero i)
        rw [zpow_neg, zpow_neg]; field_simp
      rw [this]; exact (hC.generatorValuationRing i).mul_mem (hfV i) hu1
    · exact (localizationSubring O Q).mul_mem (mem_localizationSubring_of_mem _ _ hgO) (hfP Q hQ hQh hne)
  · rintro ⟨hfK, hfV, hfP⟩
    refine ⟨?_, fun i => ?_, fun Q hQ hQh hne => ?_⟩
    · have : f = g⁻¹ * (g * f) := by field_simp
      rw [this]; exact K.mul_mem (K.inv_mem hgK) hfK
    · obtain ⟨u, -, hu2, hu0, hgu⟩ := hC.generatorMonomial_eq_zpow_mul_unit (fun _ => c) i
      have : f * (n i : L) ^ (-a i) = g * f * (n i : L) ^ (-(a i + c)) * u⁻¹ := by
        rw [hgdef, hgu, neg_add, zpow_add₀ (hC.generator_coe_ne_zero i)]
        have := zpow_ne_zero c (hC.generator_coe_ne_zero i)
        rw [zpow_neg, zpow_neg]; field_simp
      rw [this]; exact (hC.generatorValuationRing i).mul_mem (hfV i) hu2
    · obtain ⟨g', hg', hgQ⟩ := hC.exists_generatorMonomial_not_mem_other_prime N Q hQh hne
      have h1 : g⁻¹ ∈ localizationSet O Q := by
        have := inv_mem_localizationSubring O Q hgQ
        rwa [hg'] at this
      have : f = g⁻¹ * (g * f) := by field_simp
      rw [this]; exact (localizationSubring O Q).mul_mem h1 (hfP Q hQ hQh hne)

theorem exists_divisorialSet_eq_span [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (hRad : EssEtaleOverReducedIsReduced.{u}) (hEt : EssentiallyEtale O OI)
    (a : Fin r → ℤ) (hna : generatorMonomial n a ∈ LI) :
    ∃ f ∈ hC.divisorialSet a, (∀ x, x ∈ hC.divisorialSet a ↔ ∃ c ∈ O, x = c * f) ∧
      ∃ v : L, v ≠ 0 ∧ v ∈ OI ∧ v⁻¹ ∈ OI ∧ f = v * generatorMonomial n a := by
  classical
  set N : ℕ := ∑ i, (a i).natAbs
  set c : ℤ := ((m * N : ℕ) : ℤ) with hcdef
  have hc : ∀ i, 0 ≤ a i + c := by
    intro i
    have h1 : (a i).natAbs ≤ N := Finset.single_le_sum (f := fun j => (a j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : N ≤ m * N := Nat.le_mul_of_pos_left N hC.exponent_pos
    have h3 : -(a i) ≤ ((a i).natAbs : ℤ) := by omega
    have h4 : ((a i).natAbs : ℤ) ≤ (m * N : ℕ) := by exact_mod_cast h1.trans h2
    omega
  let a' : Fin r → ℕ := fun i => (a i + c).toNat
  have ha' : (fun i => (a' i : ℤ)) = fun i => a i + c := by
    funext i; exact Int.toNat_of_nonneg (hc i)
  set g := generatorMonomial n (fun _ => c) with hgdef
  have hg0 : g ≠ 0 := hC.generatorMonomial_ne_zero _
  have hgO : g ∈ O := by
    rw [hgdef]
    refine Subring.prod_mem _ fun i _ => ?_
    rw [hcdef, zpow_natCast, pow_mul]
    exact O.pow_mem (hC.generator_pow_mem i) _
  have hnaa' : generatorMonomial n (fun i => (a' i : ℤ)) = generatorMonomial n a * g := by
    rw [ha', hgdef]
    simp only [generatorMonomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => zpow_add₀ (hC.generator_coe_ne_zero i) _ _
  have hna' : generatorMonomial n (fun i => (a' i : ℤ)) ∈ LI := by
    rw [hnaa']; exact LI.mul_mem hna (hC.field_subset_inertiaField _ (hC.mem_field_of_mem_base hgO))
  obtain ⟨f', hf'D, hf'gen, v, hv0, hv1, hv2, hf'v⟩ := hC.exists_divisorialSet_eq_span_of_nonneg hK hRad hEt a' hna'
  rw [ha'] at hf'D hf'gen
  refine ⟨g⁻¹ * f', ?_, fun x => ?_, v, hv0, hv1, hv2, ?_⟩
  · rw [hC.mem_divisorialSet_iff_shift a N]
    have : g * (g⁻¹ * f') = f' := by field_simp
    rw [← hgdef, this]; exact hf'D
  · rw [hC.mem_divisorialSet_iff_shift a N, ← hgdef, hf'gen]
    constructor
    · rintro ⟨c', hc', hx⟩
      refine ⟨c', hc', ?_⟩
      have : x = g⁻¹ * (g * x) := by field_simp
      rw [this, hx]; ring
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c', hc', by field_simp⟩
  · rw [hf'v, hnaa']; field_simp

theorem span_inertiaRing_divisorialSet_eq [IsNoetherianRing O] [IsIntegrallyClosed O] [IsNoetherianRing Ot]
    (hK : KrullHeightOneDVRIntersection.{u}) (hRad : EssEtaleOverReducedIsReduced.{u}) (hEt : EssentiallyEtale O OI)
    (a : Fin r → ℤ) (hna : generatorMonomial n a ∈ LI) (z : L) :
    z ∈ Submodule.span OI (hC.divisorialSet a) ↔ ∃ y ∈ OI, z = y * generatorMonomial n a := by
  obtain ⟨f, hfD, hgen, v, hv0, hv1, hv2, hfv⟩ := hC.exists_divisorialSet_eq_span hK hRad hEt a hna
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := (hgen x).1 hx
      exact ⟨c * v, OI.mul_mem (hC.le_inertiaRing hc) hv1, by rw [hfv]; ring⟩
    | zero => exact ⟨0, OI.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a1, ha1, rfl⟩ := hx; obtain ⟨a2, ha2, rfl⟩ := hy
      exact ⟨a1 + a2, OI.add_mem ha1 ha2, by ring⟩
    | smul b x _ hx =>
      obtain ⟨a1, ha1, rfl⟩ := hx
      exact ⟨b * a1, OI.mul_mem b.2 ha1, by rw [Subring.smul_def, smul_eq_mul]; ring⟩
  · rintro ⟨y, hy, rfl⟩
    have : y * generatorMonomial n a = (⟨y * v⁻¹, OI.mul_mem hy hv2⟩ : OI) • f := by
      rw [Subring.smul_def, smul_eq_mul, hfv]; field_simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hfD)

end IsKummerInertiaTower

end Foliation.Curves.LocalToGlobal
