import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.StageChartBasic
import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.Localisation
import LargeCharacteristic.BlowUp.FlatLocal

universe u

noncomputable section

namespace LargeCharacteristic

open BlowUp

variable {R : Type u} [CommRing R] {r : ℕ}

theorem AffineStage.stageChart_monomial_mem (st : AffineStage R r) {l : Fin r → ℤ} {a : R}
    (ha : a ∈ st.J l) : Laurent.monomial l a ∈ st.algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact ha
  · exact Ideal.zero_mem _

def AffineStage.stageChartMonomial (st : AffineStage R r) (l : Fin r → ℤ) {a : R}
    (ha : a ∈ st.J l) : st.algebra :=
  ⟨Laurent.monomial l a, st.stageChart_monomial_mem ha⟩

def AffineStage.StageChartLiesOver (st : AffineStage R r) (c : ℕ) (g : R)
    (q : Ideal st.algebra) (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) : Prop :=
  ∀ (n : ℕ) (h : R) (hm : h ∈ st.J ((n * c) • st.lam)) (y : blowUpChart (st.J (c • st.lam)) g),
    (y : Localization.Away g) =
        IsLocalization.mk' (Localization.Away g) h (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) →
      (st.stageChartMonomial ((n * c) • st.lam) hm ∈ q ↔ y ∈ P)

namespace AffineStage

section ChartAux

variable (st : AffineStage R r) (c : ℕ) {g : R} (hg : g ∈ st.J (c • st.lam))

theorem stageChart_pow_le (n : ℕ) : st.J (c • st.lam) ^ n ≤ st.J ((n * c) • st.lam) := by
  induction n with
  | zero => rw [pow_zero, st.J_eq_top _ (by simp)]; exact le_top
  | succ n ih =>
    rw [pow_succ, show ((n + 1) * c) • st.lam = (n * c) • st.lam + c • st.lam by
      rw [add_mul, one_mul, add_smul]]
    exact (Ideal.mul_mono_left ih).trans (st.J_mul _ _)

theorem stageChart_J_eq_pow
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n) (n : ℕ) :
    st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, zero_mul, zero_smul, st.J_eq_top 0 le_rfl, Ideal.one_eq_top]
  · exact hc n hn

abbrev StageChartLoc := Localization.Away (st.stageChartMonomial (c • st.lam) hg)

abbrev StageChartLaurent (g : R) (r : ℕ) := Laurent (Localization.Away g) r

def stageChartBase (g : R) : st.algebra →+* StageChartLaurent g r :=
  (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R (Localization.Away g))).comp
    st.algebra.val.toRingHom

theorem stageChartBase_apply (g : R) (x : st.algebra) :
    st.stageChartBase g x =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R (Localization.Away g)) x := rfl

theorem stageChartBase_monomial (g : R) (l : Fin r → ℤ) {a : R} (ha : a ∈ st.J l) :
    st.stageChartBase g (st.stageChartMonomial l ha) =
      AddMonoidAlgebra.single l (algebraMap R (Localization.Away g) a) := by
  rw [stageChartBase_apply]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

theorem stageChart_isUnit_single {A : Type*} [CommRing A] (l : Fin r → ℤ) {a : A} (ha : IsUnit a) :
    IsUnit (AddMonoidAlgebra.single l a : Laurent A r) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨⟨AddMonoidAlgebra.single l (u : A), AddMonoidAlgebra.single (-l) (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, Units.mul_inv]
    rfl
  · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, Units.inv_mul]
    rfl

theorem stageChartBase_isUnit :
    IsUnit (st.stageChartBase g (st.stageChartMonomial (c • st.lam) hg)) := by
  rw [stageChartBase_monomial]
  exact stageChart_isUnit_single _ (IsLocalization.Away.algebraMap_isUnit g)

def stageChartTheta : st.StageChartLoc c hg →+* StageChartLaurent g r :=
  IsLocalization.Away.lift _ (st.stageChartBase_isUnit c hg)

theorem stageChartTheta_algebraMap (x : st.algebra) :
    st.stageChartTheta c hg (algebraMap _ _ x) = st.stageChartBase g x :=
  IsLocalization.Away.lift_eq _ _ _

theorem stageChartTheta_injective : Function.Injective (st.stageChartTheta c hg) := by
  classical
  rw [RingHom.injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (st.stageChartMonomial (c • st.lam) hg) x
  have h0 : st.stageChartBase g b = 0 := by
    rw [← stageChartTheta_algebraMap, ← hb, map_mul, hx, zero_mul]
  have hcoef : ∀ m, ∃ k : ℕ, g ^ k * (b : Laurent R r).coeff m = 0 := by
    intro m
    have := congrArg (fun F : StageChartLaurent g r => F.coeff m) h0
    simp only [stageChartBase_apply, AddMonoidAlgebra.coeff_mapRingHom] at this
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      IsLocalization.map_eq_zero_iff (Submonoid.powers g)] at this
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := this
    exact ⟨k, hk⟩
  choose k hk using hcoef
  set K := ∑ m ∈ (b : Laurent R r).coeff.support, k m with hK
  have hK' : ∀ m, g ^ K * (b : Laurent R r).coeff m = 0 := by
    intro m
    by_cases hm : m ∈ (b : Laurent R r).coeff.support
    · have hle : k m ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hk, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
  have hprod : st.stageChartMonomial (c • st.lam) hg ^ K * b = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    change (AddMonoidAlgebra.single (c • st.lam) g) ^ K * (b : Laurent R r) = 0
    rw [AddMonoidAlgebra.single_pow, ← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hK' _
  have hu : IsUnit (algebraMap st.algebra (st.StageChartLoc c hg)
      (st.stageChartMonomial (c • st.lam) hg)) := IsLocalization.Away.algebraMap_isUnit _
  have : x * algebraMap st.algebra (st.StageChartLoc c hg)
      (st.stageChartMonomial (c • st.lam) hg) ^ (n + K) = 0 := by
    rw [pow_add, ← mul_assoc, hb, ← map_pow, ← map_mul, mul_comm, hprod, map_zero]
  exact (hu.pow _).mul_left_eq_zero.mp this

theorem stageChartTheta_mk' (n : ℕ) {a : R} (ha : a ∈ st.J ((n * c) • st.lam)) :
    st.stageChartTheta c hg (IsLocalization.mk' _ (st.stageChartMonomial _ ha)
      (⟨_, n, rfl⟩ : Submonoid.powers (st.stageChartMonomial (c • st.lam) hg))) =
      AddMonoidAlgebra.single 0
        (IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)) := by
  have hu : IsUnit (st.stageChartTheta c hg (algebraMap _ _
      (st.stageChartMonomial (c • st.lam) hg)) ^ n) := by
    rw [stageChartTheta_algebraMap]
    exact (st.stageChartBase_isUnit c hg).pow n
  have e : IsLocalization.mk' (st.StageChartLoc c hg) (st.stageChartMonomial _ ha)
      (⟨_, n, rfl⟩ : Submonoid.powers (st.stageChartMonomial (c • st.lam) hg)) *
        algebraMap _ (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n =
      algebraMap _ _ (st.stageChartMonomial _ ha) := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  have e2 : IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) *
      algebraMap R (Localization.Away g) g ^ n = algebraMap R _ a := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  apply hu.mul_left_injective
  dsimp only
  rw [← map_pow, ← map_mul, e, map_pow, stageChartTheta_algebraMap, stageChartTheta_algebraMap,
    stageChartBase_monomial, stageChartBase_monomial,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, zero_add, e2, mul_smul]

include hg in
theorem stageChart_rep (y : blowUpChart (st.J (c • st.lam)) g) :
    ∃ (n : ℕ) (a : R), a ∈ st.J ((n * c) • st.lam) ∧
      (y : Localization.Away g) =
        IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) := by
  obtain ⟨n, a, ha, h⟩ := (mem_blowUpChart_iff _ hg y).mp y.2
  exact ⟨n, a, st.stageChart_pow_le c n ha, h⟩

def stageChartPsiFun (y : blowUpChart (st.J (c • st.lam)) g) : st.StageChartLoc c hg :=
  IsLocalization.mk' _
    (st.stageChartMonomial _ (st.stageChart_rep c hg y).choose_spec.choose_spec.1)
    (⟨_, (st.stageChart_rep c hg y).choose, rfl⟩ :
      Submonoid.powers (st.stageChartMonomial (c • st.lam) hg))

theorem stageChartTheta_psiFun (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartTheta c hg (st.stageChartPsiFun c hg y) =
      AddMonoidAlgebra.single 0 (y : Localization.Away g) := by
  rw [stageChartPsiFun, stageChartTheta_mk', ← (st.stageChart_rep c hg y).choose_spec.choose_spec.2]

def stageChartPsi : blowUpChart (st.J (c • st.lam)) g →+* st.StageChartLoc c hg where
  toFun := st.stageChartPsiFun c hg
  map_one' := st.stageChartTheta_injective c hg (by
    rw [stageChartTheta_psiFun, map_one, OneMemClass.coe_one]; rfl)
  map_mul' x y := st.stageChartTheta_injective c hg (by
    rw [map_mul, stageChartTheta_psiFun, stageChartTheta_psiFun, stageChartTheta_psiFun,
      AddMonoidAlgebra.single_mul_single, add_zero, Subalgebra.coe_mul])
  map_zero' := st.stageChartTheta_injective c hg (by
    rw [stageChartTheta_psiFun, map_zero, ZeroMemClass.coe_zero, AddMonoidAlgebra.single_zero])
  map_add' x y := st.stageChartTheta_injective c hg (by
    rw [RingHom.map_add, stageChartTheta_psiFun, stageChartTheta_psiFun, stageChartTheta_psiFun,
      Subalgebra.coe_add, AddMonoidAlgebra.single_add])

theorem stageChartTheta_psi (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartTheta c hg (st.stageChartPsi c hg y) =
      AddMonoidAlgebra.single 0 (y : Localization.Away g) :=
  st.stageChartTheta_psiFun c hg y

theorem stageChartPsi_eq (y : blowUpChart (st.J (c • st.lam)) g) (n : ℕ) {a : R}
    (ha : a ∈ st.J ((n * c) • st.lam))
    (hy : (y : Localization.Away g) =
      IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)) :
    st.stageChartPsi c hg y = IsLocalization.mk' _ (st.stageChartMonomial _ ha)
      (⟨_, n, rfl⟩ : Submonoid.powers (st.stageChartMonomial (c • st.lam) hg)) :=
  st.stageChartTheta_injective c hg (by rw [stageChartTheta_psi, stageChartTheta_mk', hy])

theorem stageChartPsi_mul_pow (y : blowUpChart (st.J (c • st.lam)) g) (n : ℕ) {a : R}
    (ha : a ∈ st.J ((n * c) • st.lam))
    (hy : (y : Localization.Away g) =
      IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)) :
    st.stageChartPsi c hg y *
        algebraMap _ (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n =
      algebraMap _ _ (st.stageChartMonomial _ ha) := by
  rw [st.stageChartPsi_eq c hg y n ha hy, ← map_pow]
  exact IsLocalization.mk'_spec _ _ _

theorem stageChartPsi_injective : Function.Injective (st.stageChartPsi c hg) := by
  intro x y h
  have := congrArg (st.stageChartTheta c hg) h
  rw [stageChartTheta_psi, stageChartTheta_psi] at this
  have h2 := congrArg (fun F : StageChartLaurent g r => F.coeff 0) this
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  exact Subtype.ext h2

def stageChartPi (x : st.StageChartLoc c hg) : Localization.Away g :=
  (st.stageChartTheta c hg x).coeff 0

theorem stageChartPi_add (x y : st.StageChartLoc c hg) :
    st.stageChartPi c hg (x + y) = st.stageChartPi c hg x + st.stageChartPi c hg y := by
  simp only [stageChartPi, RingHom.map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem stageChartPi_psi_mul (y : blowUpChart (st.J (c • st.lam)) g) (x : st.StageChartLoc c hg) :
    st.stageChartPi c hg (st.stageChartPsi c hg y * x) = y * st.stageChartPi c hg x := by
  rw [stageChartPi, stageChartPi, map_mul, stageChartTheta_psi,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

theorem stageChartPi_mem
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    (x : st.StageChartLoc c hg) :
    st.stageChartPi c hg x ∈ blowUpChart (st.J (c • st.lam)) g := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (st.stageChartMonomial (c • st.lam) hg) x
  have h1 := congrArg (fun F => (st.stageChartTheta c hg F).coeff (n • (c • st.lam))) hb
  simp only [map_mul, map_pow, stageChartTheta_algebraMap] at h1
  rw [stageChartBase_monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_mul_single_apply,
    add_neg_cancel, stageChartBase_apply, AddMonoidAlgebra.coeff_mapRingHom] at h1
  have hb' : (b : Laurent R r).coeff (n • (c • st.lam)) ∈ st.J (c • st.lam) ^ n := by
    rw [← st.stageChart_J_eq_pow c hc n, mul_smul]
    exact b.2 _
  rw [mem_blowUpChart_iff _ hg]
  refine ⟨n, _, hb', ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, stageChartPi]
  rw [← map_pow] at h1
  exact h1

theorem stageChartPi_psi (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartPi c hg (st.stageChartPsi c hg y) = y := by
  rw [stageChartPi, stageChartTheta_psi]
  simp

theorem stageChart_comap_map_psi
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) :
    (P.map (st.stageChartPsi c hg)).comap (st.stageChartPsi c hg) = P := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro y hy
  rw [Ideal.mem_comap] at hy
  have key : ∀ z ∈ P.map (st.stageChartPsi c hg), ∀ a : st.StageChartLoc c hg,
      ∃ w ∈ P, (w : Localization.Away g) = st.stageChartPi c hg (a * z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, hp, rfl⟩ := hz
      intro a
      refine ⟨p * ⟨_, st.stageChartPi_mem c hg hc a⟩, P.mul_mem_right _ hp, ?_⟩
      rw [mul_comm a, stageChartPi_psi_mul]
      rfl
    | zero =>
      intro a
      exact ⟨0, P.zero_mem, by simp [stageChartPi]⟩
    | add x y _ _ hx hy =>
      intro a
      obtain ⟨w₁, hw₁, e₁⟩ := hx a
      obtain ⟨w₂, hw₂, e₂⟩ := hy a
      refine ⟨w₁ + w₂, P.add_mem hw₁ hw₂, ?_⟩
      rw [mul_add, stageChartPi_add, ← e₁, ← e₂]
      rfl
    | smul b x _ hx =>
      intro a
      obtain ⟨w, hw, e⟩ := hx (a * b)
      refine ⟨w, hw, ?_⟩
      rw [e, smul_eq_mul, mul_assoc]
  obtain ⟨w, hw, e⟩ := key _ hy 1
  have : w = y := Subtype.ext (e.trans (by rw [one_mul, stageChartPi_psi]))
  rw [← this]
  exact hw

theorem stageChart_exists_liesOver_aux (hS2 : st.S2) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) [P.IsPrime] :
    ∃ q : Ideal st.algebra, st.IsPoint q ∧ st.stageChartMonomial (c • st.lam) hg ∉ q ∧
      st.StageChartLiesOver c g q P := by
  obtain ⟨Q, hQ, hQP⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime P).mp
    (st.stageChart_comap_map_psi c hg hc P)
  set QB := Q.comap (algebraMap st.algebra (st.StageChartLoc c hg)) with hQB
  have : QB.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hqp, hqh, hqd⟩ := homogeneousCore_isPrime st.algebra_isGraded QB
  have hgQ : st.stageChartMonomial (c • st.lam) hg ∉ QB := fun h =>
    hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit _))
  have hmono : ∀ (l : Fin r → ℤ) (x : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree l →
      (x ∈ homogeneousCore QB ↔ x ∈ QB) := fun l x hx =>
    ⟨fun h => homogeneousCore_le _ h, fun h => Ideal.subset_span ⟨h, l, hx⟩⟩
  refine ⟨homogeneousCore QB, ⟨hqp, hqh, ?_⟩, fun h => hgQ (homogeneousCore_le _ h), ?_⟩
  · show st.lam ∈ degreeSet (homogeneousCore QB)
    rw [hqd]
    by_contra hbad
    obtain ⟨φ, hφ, hφl⟩ := (hS2 QB inferInstance).2 hbad
    have hmem : c • st.lam ∈ degreeSet QB :=
      ⟨_, Laurent.monomial_isHomogeneousOfDegree (c • st.lam) g, hgQ⟩
    have h1 := hφ _ hmem
    rw [map_nsmul, nsmul_eq_mul] at h1
    have : (1 : ℤ) ≤ c := by exact_mod_cast hc1
    nlinarith
  · intro n h hm y hy
    rw [hmono _ _ (Laurent.monomial_isHomogeneousOfDegree _ _), hQB, Ideal.mem_comap,
      ← st.stageChartPsi_mul_pow c hg y n hm hy, ← hQP, Ideal.mem_comap]
    constructor
    · intro h'
      rcases hQ.mem_or_mem h' with h'' | h''
      · exact h''
      · exact absurd (hQ.mem_of_pow_mem _ h'') hgQ
    · intro h'
      exact Q.mul_mem_right _ h'

theorem stageChart_exists_homogeneous_not_mem_aux (hS2 : st.S2) (hc1 : 1 ≤ c)
    (q : Ideal st.algebra) (hq : st.IsPoint q)
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (hfree : degreeGroup q = ⊤)
    (l : Fin r → ℤ) :
    ∃ (n : ℕ) (s : st.algebra),
      (s : Laurent R r).IsHomogeneousOfDegree (l + (n * c) • st.lam) ∧ s ∉ q := by
  have := hq.1
  set N : Set (Fin r → ℤ) := {l | ∃ n : ℕ, l + (n * c) • st.lam ∈ degreeSet q} with hN
  have hsub : ∀ l ∈ degreeSet q, l ∈ N := fun l hl => ⟨0, by simpa using hl⟩
  have hadd : ∀ l m, l ∈ N → m ∈ N → l + m ∈ N := by
    rintro l m ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    have := (degreeSet_zero_mem_add_mem q).2 _ _ h₁ h₂
    convert this using 1
    rw [add_mul, add_smul]
    abel
  have hcl : ∀ n : ℕ, (n * c) • st.lam ∈ N := by
    intro n
    apply hsub
    rw [mul_smul]
    exact AddSubmonoid.nsmul_mem (degreeMonoid q)
      (⟨_, Laurent.monomial_isHomogeneousOfDegree (c • st.lam) g, hg'⟩ : c • st.lam ∈ degreeSet q) n
  have hneg : ∀ ν ∈ degreeSet q, -ν ∈ N := by
    intro ν hν
    obtain ⟨c', M, hc', hM⟩ := (hS2 q hq.1).1 hq.2.2 (-ν)
    have hY : ((c - 1) * M) • st.lam ∈ degreeSet q :=
      AddSubmonoid.nsmul_mem (degreeMonoid q) hq.2.2 _
    have hXY := (degreeSet_zero_mem_add_mem q).2 _ _ hM hY
    have h1 : c' • (-ν) ∈ N := by
      refine ⟨M, ?_⟩
      convert hXY using 1
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
        Pi.intCast_apply, zsmul_eq_mul]
      push_cast [Nat.cast_sub hc1]
      ring
    have h2 : (c' - 1) • ν ∈ N := hsub _ (AddSubmonoid.nsmul_mem (degreeMonoid q) hν _)
    convert hadd _ _ h1 h2 using 1
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast [Nat.cast_sub hc']
    ring
  have hl : l ∈ AddSubgroup.closure (degreeSet q) := by
    change l ∈ degreeGroup q
    rw [hfree]
    trivial
  have hlN : l ∈ N := by
    induction hl using AddSubgroup.closure_induction with
    | mem x hx => exact hsub x hx
    | zero => exact hsub 0 (degreeSet_zero_mem_add_mem q).1
    | add x y _ _ hx hy => exact hadd x y hx hy
    | neg x _ hx =>
      obtain ⟨n, hn⟩ := hx
      convert hadd _ _ (hneg _ hn) (hcl n) using 1
      abel
  obtain ⟨n, s, hs, hsq⟩ := hlN
  exact ⟨n, s, hs, hsq⟩

theorem stageChart_eq_monomial (x : st.algebra) {l : Fin r → ℤ}
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) :
    x = st.stageChartMonomial l (x.2 l) :=
  Subtype.ext (eq_monomial_of_isHomogeneousOfDegree hx)

theorem stageChart_one_isHomogeneousOfDegree :
    ((1 : st.algebra) : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

theorem stageChart_pow_isHomogeneousOfDegree (n : ℕ) :
    ((st.stageChartMonomial (c • st.lam) hg ^ n : st.algebra) : Laurent R r).IsHomogeneousOfDegree
      ((n * c) • st.lam) := by
  rw [SubmonoidClass.coe_pow]
  change Laurent.IsHomogeneousOfDegree (AddMonoidAlgebra.single (c • st.lam) g ^ n : Laurent R r) _
  rw [AddMonoidAlgebra.single_pow, mul_smul]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

theorem stageChart_exists_frac
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    (x : st.algebra) (n : ℕ) (hx : (x : Laurent R r).IsHomogeneousOfDegree ((n * c) • st.lam)) :
    ∃ z : blowUpChart (st.J (c • st.lam)) g,
      st.stageChartPsi c hg z *
          algebraMap _ (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n =
        algebraMap _ _ x ∧
      ∀ (q' : Ideal st.algebra) (P' : Ideal (blowUpChart (st.J (c • st.lam)) g)),
        st.StageChartLiesOver c g q' P' → (x ∈ q' ↔ z ∈ P') := by
  have ha : (x : Laurent R r).coeff ((n * c) • st.lam) ∈ st.J ((n * c) • st.lam) := x.2 _
  have hz : IsLocalization.mk' (Localization.Away g) ((x : Laurent R r).coeff ((n * c) • st.lam))
      (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) ∈ blowUpChart (st.J (c • st.lam)) g :=
    (mem_blowUpChart_iff _ hg _).mpr
      ⟨n, _, by rw [← st.stageChart_J_eq_pow c hc n]; exact ha, rfl⟩
  have e := st.stageChart_eq_monomial x hx
  refine ⟨⟨_, hz⟩, (st.stageChartPsi_mul_pow c hg ⟨_, hz⟩ n ha rfl).trans (congrArg _ e.symm), ?_⟩
  intro q' P' hq'
  have := hq' n _ ha ⟨_, hz⟩ rfl
  rw [← e] at this
  exact this

section Local

variable (q : Ideal st.algebra) [q.IsPrime]

def StageChartHom (l : Fin r → ℤ) (w : Localization.AtPrime q) : Prop :=
  ∃ (d : Fin r → ℤ) (x t : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree (l + d) ∧
    (t : Laurent R r).IsHomogeneousOfDegree d ∧ t ∉ q ∧
    w * algebraMap st.algebra (Localization.AtPrime q) t =
      algebraMap st.algebra (Localization.AtPrime q) x

variable {st q}

theorem stageChartHom_of_homogeneous {l : Fin r → ℤ} (x : st.algebra)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) :
    st.StageChartHom q l (algebraMap st.algebra (Localization.AtPrime q) x) :=
  ⟨0, x, 1, by rwa [add_zero], st.stageChart_one_isHomogeneousOfDegree,
    (Ideal.ne_top_iff_one q).1 Ideal.IsPrime.ne_top', by rw [map_one, mul_one]⟩

theorem stageChartHom_one : st.StageChartHom q 0 (1 : Localization.AtPrime q) := by
  simpa using st.stageChartHom_of_homogeneous (q := q) 1 st.stageChart_one_isHomogeneousOfDegree

theorem stageChartHom_mul {l m : Fin r → ℤ} {w w' : Localization.AtPrime q}
    (h : st.StageChartHom q l w) (h' : st.StageChartHom q m w') :
    st.StageChartHom q (l + m) (w * w') := by
  obtain ⟨d, x, t, hx, ht, htq, e⟩ := h
  obtain ⟨d', x', t', hx', ht', htq', e'⟩ := h'
  refine ⟨d + d', x * x', t * t', ?_, isHomogeneousOfDegree_mul ht ht',
    fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim htq htq', ?_⟩
  · have := isHomogeneousOfDegree_mul hx hx'
    rw [Subalgebra.coe_mul]
    convert this using 1
    abel
  · rw [map_mul, map_mul, ← e, ← e']
    ring

theorem stageChartHom_congr {l l' : Fin r → ℤ} {w : Localization.AtPrime q}
    (h : st.StageChartHom q l w) (hl : l = l') : st.StageChartHom q l' w := hl ▸ h

theorem stageChartHom_zpow (u : (Localization.AtPrime q)ˣ) {e : Fin r → ℤ}
    (hu : st.StageChartHom q e (u : Localization.AtPrime q))
    (hu' : st.StageChartHom q (-e) (↑u⁻¹ : Localization.AtPrime q)) (k : ℤ) :
    st.StageChartHom q (k • e) (↑(u ^ k) : Localization.AtPrime q) := by
  induction k using Int.induction_on with
  | zero => simpa using st.stageChartHom_one (q := q)
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul]
    exact stageChartHom_congr (stageChartHom_mul ih hu) (by rw [add_smul, one_smul])
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul]
    exact stageChartHom_congr (stageChartHom_mul ih hu') (by rw [sub_smul, one_smul, sub_eq_add_neg])

theorem stageChartHom_prod (u : Fin r → (Localization.AtPrime q)ˣ)
    (hu : ∀ i, st.StageChartHom q (Pi.single i 1) (u i : Localization.AtPrime q))
    (hu' : ∀ i, st.StageChartHom q (-Pi.single i 1) (↑(u i)⁻¹ : Localization.AtPrime q))
    (l : Fin r → ℤ) :
    st.StageChartHom q l (↑(∏ i, u i ^ l i) : Localization.AtPrime q) := by
  classical
  have key : ∀ s : Finset (Fin r), st.StageChartHom q (∑ i ∈ s, l i • Pi.single i 1)
      (↑(∏ i ∈ s, u i ^ l i) : Localization.AtPrime q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using st.stageChartHom_one (q := q)
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Units.val_mul]
      exact stageChartHom_mul (st.stageChartHom_zpow _ (hu i) (hu' i) _) ih
  refine stageChartHom_congr (key Finset.univ) ?_
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end Local

theorem stageChart_prod_isHomogeneousOfDegree {ι : Type*} (s : Finset ι) (x : ι → Laurent R r)
    (d : ι → Fin r → ℤ) (h : ∀ i ∈ s, (x i).IsHomogeneousOfDegree (d i)) :
    (∏ i ∈ s, x i).IsHomogeneousOfDegree (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isHomogeneousOfDegree_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem stageChart_bot_isHomogeneous : IsHomogeneousIdealOf (⊥ : Ideal st.algebra) := by
  intro x hx l h
  rw [Ideal.mem_bot] at hx ⊢
  subst hx
  apply Subtype.ext
  simp [Laurent.component, Laurent.monomial]

theorem stageChart_exists_homogeneous_ann (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) {x : st.algebra}
    (hx : algebraMap st.algebra (Localization.AtPrime q) x = 0) :
    ∃ (e : Fin r → ℤ) (t : st.algebra), (t : Laurent R r).IsHomogeneousOfDegree e ∧ t ∉ q ∧
      t * x = 0 := by
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ x).mp hx
  obtain ⟨t, ⟨e, he⟩, htq, htx⟩ := exists_homogeneous_mul_mem_of_mul_mem st.algebra_isGraded q hq ⊥
    st.stageChart_bot_isHomogeneous hs (by rw [Ideal.mem_bot]; exact hsx)
  exact ⟨e, t, he, htq, by rwa [Ideal.mem_bot] at htx⟩

theorem stageChartHom_sum_eq_zero (q : Ideal st.algebra) [q.IsPrime] (hqh : IsHomogeneousIdealOf q)
    {S : Finset (Fin r → ℤ)} (v : (Fin r → ℤ) → Localization.AtPrime q)
    (hv : ∀ l ∈ S, st.StageChartHom q l (v l)) (hsum : ∑ l ∈ S, v l = 0) :
    ∀ l ∈ S, v l = 0 := by
  classical
  choose! d x t hx ht htq he using hv
  set T : st.algebra := ∏ l ∈ S, t l with hTdef
  set w : (Fin r → ℤ) → st.algebra := fun l => x l * ∏ l' ∈ S.erase l, t l' with hwdef
  set D : Fin r → ℤ := ∑ l ∈ S, d l with hD
  have hw : ∀ l ∈ S, v l * algebraMap st.algebra (Localization.AtPrime q) T =
      algebraMap st.algebra (Localization.AtPrime q) (w l) := by
    intro l hl
    rw [hTdef, ← Finset.mul_prod_erase S t hl, map_mul, ← mul_assoc, he l hl, ← map_mul]
  have hwdeg : ∀ l ∈ S, ((w l : st.algebra) : Laurent R r).IsHomogeneousOfDegree (l + D) := by
    intro l hl
    rw [hwdef, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    have := isHomogeneousOfDegree_mul (hx l hl)
      (stageChart_prod_isHomogeneousOfDegree (S.erase l) (fun l' => (t l' : Laurent R r)) d
        (fun l' hl' => ht l' (Finset.mem_of_mem_erase hl')))
    convert this using 1
    rw [hD, ← Finset.add_sum_erase S d hl]
    abel
  have hT : T ∉ q := by
    rw [hTdef]
    intro h
    obtain ⟨l, hl, hlq⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact htq l hl hlq
  have h0 : algebraMap st.algebra (Localization.AtPrime q) (∑ l ∈ S, w l) = 0 := by
    rw [RingHom.map_finsetSum, ← Finset.sum_congr rfl hw, ← Finset.sum_mul, hsum, zero_mul]
  obtain ⟨e, s, hs, hsq, hsw⟩ := st.stageChart_exists_homogeneous_ann q hqh h0
  intro l₀ hl₀
  have hsw0 : s * w l₀ = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero]
    have hh := isHomogeneousOfDegree_mul hs (hwdeg l₀ hl₀)
    rw [eq_monomial_of_isHomogeneousOfDegree hh]
    have hc0 : ((s * ∑ l ∈ S, w l : st.algebra) : Laurent R r).coeff (e + (l₀ + D)) = 0 := by
      rw [hsw]
      simp
    rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single l₀] at hc0
    · rw [hc0]
      simp [Laurent.monomial]
    · intro l hl hne
      apply isHomogeneousOfDegree_mul hs (hwdeg l hl)
      intro heq
      exact hne (add_right_cancel (add_left_cancel heq)).symm
    · intro h
      exact absurd hl₀ h
  have hsu : IsUnit (algebraMap st.algebra (Localization.AtPrime q) s) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨s, hsq⟩ : q.primeCompl)
  have hTu : IsUnit (algebraMap st.algebra (Localization.AtPrime q) T) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨T, hT⟩ : q.primeCompl)
  have hw0 : algebraMap st.algebra (Localization.AtPrime q) (w l₀) = 0 := by
    have := congrArg (algebraMap st.algebra (Localization.AtPrime q)) hsw0
    rw [map_mul, map_zero] at this
    exact hsu.mul_right_eq_zero.mp this
  rw [← hw l₀ hl₀] at hw0
  exact hTu.mul_left_eq_zero.mp hw0
section Maps

variable (q : Ideal st.algebra) [q.IsPrime] (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q)

include hg' in
theorem stageChart_isUnit_gp :
    IsUnit (algebraMap st.algebra (Localization.AtPrime q) (st.stageChartMonomial (c • st.lam) hg)) :=
  IsLocalization.map_units (Localization.AtPrime q) (⟨_, hg'⟩ : q.primeCompl)

def stageChartKappa : st.StageChartLoc c hg →+* Localization.AtPrime q :=
  IsLocalization.Away.lift _ (st.stageChart_isUnit_gp c hg q hg')

theorem stageChartKappa_algebraMap (x : st.algebra) :
    st.stageChartKappa c hg q hg' (algebraMap _ _ x) = algebraMap _ _ x :=
  IsLocalization.Away.lift_eq _ _ _

def stageChartPhi0 : blowUpChart (st.J (c • st.lam)) g →+* Localization.AtPrime q :=
  (st.stageChartKappa c hg q hg').comp (st.stageChartPsi c hg)

theorem stageChartPhi0_of_psi {y : blowUpChart (st.J (c • st.lam)) g} {n : ℕ} {x : st.algebra}
    (h : st.stageChartPsi c hg y *
      algebraMap _ (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n =
        algebraMap _ _ x) :
    st.stageChartPhi0 c hg q hg' y *
        algebraMap _ (Localization.AtPrime q) (st.stageChartMonomial (c • st.lam) hg) ^ n =
      algebraMap _ _ x := by
  have := congrArg (st.stageChartKappa c hg q hg') h
  rwa [map_mul, map_pow, stageChartKappa_algebraMap, stageChartKappa_algebraMap] at this

theorem stageChartPhi0_mem_maximalIdeal_iff (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    (hqP : st.StageChartLiesOver c g q P) (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartPhi0 c hg q hg' y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ↔ y ∈ P := by
  obtain ⟨n, a, ha, hy⟩ := st.stageChart_rep c hg y
  have h := st.stageChartPhi0_of_psi c hg q hg' (st.stageChartPsi_mul_pow c hg y n ha hy)
  rw [← Ideal.mul_unit_mem_iff_mem _ ((st.stageChart_isUnit_gp c hg q hg').pow n), h,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ q, hqP n a ha y hy]

variable (hS2 : st.S2) (hc1 : 1 ≤ c)
  (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
  (hq : st.IsPoint q) (hfree : degreeGroup q = ⊤)

include hS2 hc1 hc hq hfree in

theorem stageChart_decomp (l : Fin r → ℤ) (x : st.algebra)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) :
    ∃ (z : blowUpChart (st.J (c • st.lam)) g) (u : (Localization.AtPrime q)ˣ),
      algebraMap st.algebra (Localization.AtPrime q) x = st.stageChartPhi0 c hg q hg' z * u ∧
      ∀ (q' : Ideal st.algebra) (P' : Ideal (blowUpChart (st.J (c • st.lam)) g)),
        q'.IsPrime → q' ≤ q → st.StageChartLiesOver c g q' P' → (x ∈ q' ↔ z ∈ P') := by
  obtain ⟨n, s, hs, hsq⟩ := st.stageChart_exists_homogeneous_not_mem_aux c hg hS2 hc1 q hq hg'
    hfree (-l)
  have hxs : ((x * s : st.algebra) : Laurent R r).IsHomogeneousOfDegree ((n * c) • st.lam) := by
    rw [Subalgebra.coe_mul]
    convert isHomogeneousOfDegree_mul hx hs using 1
    abel
  obtain ⟨z, hz1, hz2⟩ := st.stageChart_exists_frac c hg hc (x * s) n hxs
  have h1 := st.stageChartPhi0_of_psi c hg q hg' hz1
  have hsu : IsUnit (algebraMap st.algebra (Localization.AtPrime q) s) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨s, hsq⟩ : q.primeCompl)
  refine ⟨z, ((st.stageChart_isUnit_gp c hg q hg').pow n).unit * hsu.unit⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, IsUnit.unit_spec, ← mul_assoc, h1, map_mul, mul_assoc]
    rw [IsUnit.mul_val_inv, mul_one]
  · intro q' P' hq' hle hq'P'
    rw [← hz2 q' P' hq'P']
    constructor
    · intro h
      exact q'.mul_mem_right _ h
    · intro h
      exact (hq'.mem_or_mem h).resolve_right fun h' => hsq (hle h')

variable (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) (hqP : st.StageChartLiesOver c g q P)

include hS2 hc1 hc hq hfree hqP in
theorem stageChartHom_zero_frac {w : Localization.AtPrime q} (hw : st.StageChartHom q 0 w) :
    ∃ y u : blowUpChart (st.J (c • st.lam)) g, u ∉ P ∧
      w * st.stageChartPhi0 c hg q hg' u = st.stageChartPhi0 c hg q hg' y := by
  obtain ⟨d, x, t, hx, ht, htq, e⟩ := hw
  rw [zero_add] at hx
  obtain ⟨n, s, hs, hsq⟩ := st.stageChart_exists_homogeneous_not_mem_aux c hg hS2 hc1 q hq hg'
    hfree (-d)
  have hxs : ((x * s : st.algebra) : Laurent R r).IsHomogeneousOfDegree ((n * c) • st.lam) := by
    rw [Subalgebra.coe_mul]
    convert isHomogeneousOfDegree_mul hx hs using 1
    abel
  have hts : ((t * s : st.algebra) : Laurent R r).IsHomogeneousOfDegree ((n * c) • st.lam) := by
    rw [Subalgebra.coe_mul]
    convert isHomogeneousOfDegree_mul ht hs using 1
    abel
  obtain ⟨y, hy1, -⟩ := st.stageChart_exists_frac c hg hc (x * s) n hxs
  obtain ⟨u, hu1, hu2⟩ := st.stageChart_exists_frac c hg hc (t * s) n hts
  refine ⟨y, u, fun hu => ?_, ?_⟩
  · have := (hu2 q P hqP).mpr hu
    exact (Ideal.IsPrime.mem_or_mem ‹_› this).elim htq hsq
  · have h1 := st.stageChartPhi0_of_psi c hg q hg' hy1
    have h2 := st.stageChartPhi0_of_psi c hg q hg' hu1
    refine (((st.stageChart_isUnit_gp c hg q hg').pow n).mul_left_inj).mp ?_
    rw [mul_assoc, h2, h1, map_mul, map_mul, ← mul_assoc, e]

include hS2 hc1 hc hq hfree hqP in
theorem stageChartPhi0_eq_zero {y : blowUpChart (st.J (c • st.lam)) g}
    (hy : st.stageChartPhi0 c hg q hg' y = 0) :
    ∃ v : blowUpChart (st.J (c • st.lam)) g, v ∉ P ∧ v * y = 0 := by
  obtain ⟨n, a, ha, hya⟩ := st.stageChart_rep c hg y
  have h1 := st.stageChartPhi0_of_psi c hg q hg' (st.stageChartPsi_mul_pow c hg y n ha hya)
  rw [hy, zero_mul] at h1
  obtain ⟨e, t, ht, htq, htx⟩ := st.stageChart_exists_homogeneous_ann q hq.2.1 h1.symm
  obtain ⟨n', s, hs, hsq⟩ := st.stageChart_exists_homogeneous_not_mem_aux c hg hS2 hc1 q hq hg'
    hfree (-e)
  have hst : ((s * t : st.algebra) : Laurent R r).IsHomogeneousOfDegree ((n' * c) • st.lam) := by
    rw [Subalgebra.coe_mul]
    convert isHomogeneousOfDegree_mul hs ht using 1
    abel
  obtain ⟨v, hv1, hv2⟩ := st.stageChart_exists_frac c hg hc (s * t) n' hst
  refine ⟨v, fun hv => ?_, ?_⟩
  · have := (hv2 q P hqP).mpr hv
    exact (Ideal.IsPrime.mem_or_mem ‹_› this).elim hsq htq
  · apply st.stageChartPsi_injective c hg
    rw [map_mul, map_zero]
    have hG : IsUnit (algebraMap st.algebra (st.StageChartLoc c hg)
        (st.stageChartMonomial (c • st.lam) hg) ^ (n' + n)) :=
      (IsLocalization.Away.algebraMap_isUnit _).pow _
    apply hG.mul_left_injective
    dsimp only
    calc st.stageChartPsi c hg v * st.stageChartPsi c hg y *
          algebraMap st.algebra (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ (n' + n)
        = (st.stageChartPsi c hg v *
            algebraMap st.algebra (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n') *
          (st.stageChartPsi c hg y *
            algebraMap st.algebra (st.StageChartLoc c hg) (st.stageChartMonomial (c • st.lam) hg) ^ n) := by
          ring
      _ = algebraMap st.algebra (st.StageChartLoc c hg) (s * (t * st.stageChartMonomial _ ha)) := by
          rw [hv1, st.stageChartPsi_mul_pow c hg y n ha hya, ← map_mul, mul_assoc]
      _ = 0 * algebraMap st.algebra (st.StageChartLoc c hg)
            (st.stageChartMonomial (c • st.lam) hg) ^ (n' + n) := by
          rw [htx, mul_zero, map_zero, zero_mul]

end Maps

section Flat

variable (q : Ideal st.algebra) [q.IsPrime] (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q)
  (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) [P.IsPrime]
  (hqP : st.StageChartLiesOver c g q P)

include hqP in
theorem stageChartPhi0_isUnit (y : P.primeCompl) : IsUnit (st.stageChartPhi0 c hg q hg' y) :=
  IsLocalRing.notMem_maximalIdeal.mp fun h =>
    y.2 ((st.stageChartPhi0_mem_maximalIdeal_iff c hg q hg' P hqP y).mp h)

def stageChartPhi : Localization.AtPrime P →+* Localization.AtPrime q :=
  IsLocalization.lift (M := P.primeCompl) (st.stageChartPhi0_isUnit c hg q hg' P hqP)

theorem stageChartPhi_algebraMap (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartPhi c hg q hg' P hqP (algebraMap _ _ y) = st.stageChartPhi0 c hg q hg' y :=
  IsLocalization.lift_eq _ _

theorem stageChartPhi_mk'_mul (y : blowUpChart (st.J (c • st.lam)) g) (w : P.primeCompl) :
    st.stageChartPhi c hg q hg' P hqP (IsLocalization.mk' (Localization.AtPrime P) y w) *
        st.stageChartPhi0 c hg q hg' w =
      st.stageChartPhi0 c hg q hg' y := by
  rw [← st.stageChartPhi_algebraMap c hg q hg' P hqP, ← st.stageChartPhi_algebraMap c hg q hg' P hqP,
    ← map_mul, IsLocalization.mk'_spec]

theorem stageChartPhi_isLocalHom : IsLocalHom (st.stageChartPhi c hg q hg' P hqP) := by
  constructor
  intro a ha
  obtain ⟨⟨y, w⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
  by_contra hna
  have hm : IsLocalization.mk' (Localization.AtPrime P) y w ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := hna
  have hyP : y ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime P) P y w).mp hm
  have hu : IsUnit (st.stageChartPhi0 c hg q hg' y) := by
    rw [← st.stageChartPhi_mk'_mul c hg q hg' P hqP]
    exact ha.mul (st.stageChartPhi0_isUnit c hg q hg' P hqP w)
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu)
    ((st.stageChartPhi0_mem_maximalIdeal_iff c hg q hg' P hqP y).mpr hyP)

def stageChartUnitOf (s : st.algebra) (hsq : s ∉ q) (n : ℕ) : (Localization.AtPrime q)ˣ :=
  (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hsq⟩ : q.primeCompl)).unit *
    ((st.stageChart_isUnit_gp c hg q hg').pow n).unit⁻¹

theorem stageChartUnitOf_hom (s : st.algebra) (hsq : s ∉ q) (n : ℕ) (e : Fin r → ℤ)
    (hs : (s : Laurent R r).IsHomogeneousOfDegree (e + (n * c) • st.lam)) :
    st.StageChartHom q e (st.stageChartUnitOf c hg q hg' s hsq n : Localization.AtPrime q) ∧
      st.StageChartHom q (-e) (↑(st.stageChartUnitOf c hg q hg' s hsq n)⁻¹ : Localization.AtPrime q) := by
  constructor
  · refine ⟨(n * c) • st.lam, s, _, hs, st.stageChart_pow_isHomogeneousOfDegree c hg n, ?_, ?_⟩
    · intro h
      exact hg' (Ideal.IsPrime.mem_of_pow_mem ‹_› n h)
    · rw [stageChartUnitOf, Units.val_mul, IsUnit.unit_spec, map_pow, mul_assoc, IsUnit.val_inv_mul,
        mul_one]
  · refine ⟨e + (n * c) • st.lam, st.stageChartMonomial (c • st.lam) hg ^ n, s, ?_, hs, hsq, ?_⟩
    · convert st.stageChart_pow_isHomogeneousOfDegree c hg n using 1
      abel
    · rw [stageChartUnitOf, mul_inv_rev, inv_inv, Units.val_mul, IsUnit.unit_spec, map_pow,
        mul_assoc]
      rw [show ((IsLocalization.map_units (Localization.AtPrime q)
          (⟨s, hsq⟩ : q.primeCompl)).unit⁻¹ : (Localization.AtPrime q)ˣ) *
            algebraMap st.algebra (Localization.AtPrime q) s = 1 from
        IsUnit.val_inv_mul _, mul_one]

end Flat

theorem stageChart_sum_components (b : st.algebra) :
    b = ∑ l ∈ (b : Laurent R r).coeff.support,
      (⟨Laurent.component (b : Laurent R r) l, st.algebra_isGraded _ b.2 l⟩ : st.algebra) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (b : Laurent R r)]
  simp [Finsupp.sum, Laurent.component, Laurent.monomial]

theorem stageChart_laurent_sum (F : Laurent R r) :
    F = ∑ l ∈ F.coeff.support, AddMonoidAlgebra.single l (F.coeff l) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  rfl

section Laurent

variable (q : Ideal st.algebra) [q.IsPrime] (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q)
  (P : Ideal (blowUpChart (st.J (c • st.lam)) g)) [P.IsPrime]
  (hqP : st.StageChartLiesOver c g q P)
  (hS2 : st.S2) (hc1 : 1 ≤ c)
  (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
  (hq : st.IsPoint q) (hfree : degreeGroup q = ⊤)

include hg hg' hS2 hc1 hq hfree in
theorem stageChart_exists_sigma (i : Fin r) :
    ∃ (n : ℕ) (s : st.algebra),
      (s : Laurent R r).IsHomogeneousOfDegree (Pi.single i 1 + (n * c) • st.lam) ∧ s ∉ q :=
  st.stageChart_exists_homogeneous_not_mem_aux c hg hS2 hc1 q hq hg' hfree _

def stageChartSigma (i : Fin r) : (Localization.AtPrime q)ˣ :=
  st.stageChartUnitOf c hg q hg'
    (st.stageChart_exists_sigma c hg q hg' hS2 hc1 hq hfree i).choose_spec.choose
    (st.stageChart_exists_sigma c hg q hg' hS2 hc1 hq hfree i).choose_spec.choose_spec.2
    (st.stageChart_exists_sigma c hg q hg' hS2 hc1 hq hfree i).choose

theorem stageChartSigma_hom (i : Fin r) :
    st.StageChartHom q (Pi.single i 1)
        (st.stageChartSigma c hg q hg' hS2 hc1 hq hfree i : Localization.AtPrime q) ∧
      st.StageChartHom q (-Pi.single i 1)
        (↑(st.stageChartSigma c hg q hg' hS2 hc1 hq hfree i)⁻¹ : Localization.AtPrime q) :=
  st.stageChartUnitOf_hom c hg q hg' _ _ _ _
    (st.stageChart_exists_sigma c hg q hg' hS2 hc1 hq hfree i).choose_spec.choose_spec.1

def stageChartChi : Multiplicative (Fin r → ℤ) →* (Localization.AtPrime q)ˣ where
  toFun l := ∏ i, st.stageChartSigma c hg q hg' hS2 hc1 hq hfree i ^ (Multiplicative.toAdd l i)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

theorem stageChartChi_hom (l : Fin r → ℤ) :
    st.StageChartHom q l
      (st.stageChartChi c hg q hg' hS2 hc1 hq hfree (Multiplicative.ofAdd l) : Localization.AtPrime q) :=
  st.stageChartHom_prod _ (fun i => (st.stageChartSigma_hom c hg q hg' hS2 hc1 hq hfree i).1)
    (fun i => (st.stageChartSigma_hom c hg q hg' hS2 hc1 hq hfree i).2) l

theorem stageChartChi_inv_hom (l : Fin r → ℤ) :
    st.StageChartHom q (-l)
      (↑(st.stageChartChi c hg q hg' hS2 hc1 hq hfree (Multiplicative.ofAdd l))⁻¹ :
        Localization.AtPrime q) := by
  rw [← map_inv, ← ofAdd_neg]
  exact st.stageChartChi_hom c hg q hg' hS2 hc1 hq hfree (-l)

def stageChartBigPhi : Laurent (Localization.AtPrime P) r →+* Localization.AtPrime q :=
  AddMonoidAlgebra.liftNCRingHom (st.stageChartPhi c hg q hg' P hqP)
    ((Units.coeHom _).comp (st.stageChartChi c hg q hg' hS2 hc1 hq hfree))
    (fun _ _ => Commute.all _ _)

theorem stageChartBigPhi_single (l : Fin r → ℤ) (a : Localization.AtPrime P) :
    st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree (AddMonoidAlgebra.single l a) =
      st.stageChartPhi c hg q hg' P hqP a *
        (st.stageChartChi c hg q hg' hS2 hc1 hq hfree (Multiplicative.ofAdd l) :
          Localization.AtPrime q) := by
  simp [stageChartBigPhi]

theorem stageChartBigPhi_const (y : blowUpChart (st.J (c • st.lam)) g) :
    st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree
        (AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) y)) =
      st.stageChartPhi0 c hg q hg' y := by
  rw [stageChartBigPhi_single, ofAdd_zero, map_one, Units.val_one, mul_one, stageChartPhi_algebraMap]

include hqP in
theorem stageChartPhi0_hom (y : blowUpChart (st.J (c • st.lam)) g) :
    st.StageChartHom q 0 (st.stageChartPhi0 c hg q hg' y) := by
  obtain ⟨n, a, ha, hy⟩ := st.stageChart_rep c hg y
  have h := st.stageChartPhi0_of_psi c hg q hg' (st.stageChartPsi_mul_pow c hg y n ha hy)
  refine ⟨(n * c) • st.lam, st.stageChartMonomial _ ha, _, ?_,
    st.stageChart_pow_isHomogeneousOfDegree c hg n, fun h' => hg' (Ideal.IsPrime.mem_of_pow_mem ‹_› n h'),
    ?_⟩
  · rw [zero_add]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  · rw [map_pow]
    exact h

theorem stageChartPhi0_inv_hom (w : P.primeCompl) :
    st.StageChartHom q 0
      (↑(st.stageChartPhi0_isUnit c hg q hg' P hqP w).unit⁻¹ : Localization.AtPrime q) := by
  obtain ⟨n, a, ha, hy⟩ := st.stageChart_rep c hg (w : blowUpChart (st.J (c • st.lam)) g)
  have h := st.stageChartPhi0_of_psi c hg q hg' (st.stageChartPsi_mul_pow c hg _ n ha hy)
  refine ⟨(n * c) • st.lam, st.stageChartMonomial (c • st.lam) hg ^ n, st.stageChartMonomial _ ha, ?_,
    Laurent.monomial_isHomogeneousOfDegree _ _,
    fun h' => w.2 ((hqP n a ha _ hy).mp h'), ?_⟩
  · rw [zero_add]
    exact st.stageChart_pow_isHomogeneousOfDegree c hg n
  · rw [← h, ← mul_assoc, IsUnit.val_inv_mul, one_mul, map_pow]

theorem stageChartPhi_hom (a : Localization.AtPrime P) :
    st.StageChartHom q 0 (st.stageChartPhi c hg q hg' P hqP a) := by
  obtain ⟨⟨y, w⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
  have h := st.stageChartPhi_mk'_mul c hg q hg' P hqP y w
  have e : st.stageChartPhi c hg q hg' P hqP (IsLocalization.mk' (Localization.AtPrime P) y w) =
      st.stageChartPhi0 c hg q hg' y *
        ↑(st.stageChartPhi0_isUnit c hg q hg' P hqP w).unit⁻¹ := by
    rw [← h, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [e]
  exact stageChartHom_congr (stageChartHom_mul (st.stageChartPhi0_hom c hg q hg' P hqP y)
    (st.stageChartPhi0_inv_hom c hg q hg' P hqP w)) (add_zero _)

theorem stageChartBigPhi_single_hom (l : Fin r → ℤ) (a : Localization.AtPrime P) :
    st.StageChartHom q l
      (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree (AddMonoidAlgebra.single l a)) := by
  rw [stageChartBigPhi_single]
  exact stageChartHom_congr (stageChartHom_mul (st.stageChartPhi_hom c hg q hg' P hqP a)
    (st.stageChartChi_hom c hg q hg' hS2 hc1 hq hfree l)) (zero_add _)

include hc in
theorem stageChart_expr (b : st.algebra) :
    ∃ (F : Laurent (Localization.AtPrime P) r) (u : blowUpChart (st.J (c • st.lam)) g), u ∉ P ∧
      algebraMap st.algebra (Localization.AtPrime q) b * st.stageChartPhi0 c hg q hg' u =
        st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree F := by
  classical
  set E : Localization.AtPrime q → Prop := fun w =>
    ∃ (F : Laurent (Localization.AtPrime P) r) (u : blowUpChart (st.J (c • st.lam)) g), u ∉ P ∧
      w * st.stageChartPhi0 c hg q hg' u = st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree F
    with hE
  have hhom : ∀ (l : Fin r → ℤ) (x : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree l →
      E (algebraMap st.algebra (Localization.AtPrime q) x) := by
    intro l x hx
    set χ := st.stageChartChi c hg q hg' hS2 hc1 hq hfree (Multiplicative.ofAdd l)
    have hv : st.StageChartHom q 0
        (algebraMap st.algebra (Localization.AtPrime q) x * ↑χ⁻¹) :=
      stageChartHom_congr (stageChartHom_mul (stageChartHom_of_homogeneous x hx)
        (st.stageChartChi_inv_hom c hg q hg' hS2 hc1 hq hfree l)) (add_neg_cancel l)
    obtain ⟨y, u, hu, e⟩ := st.stageChartHom_zero_frac c hg q hg' hS2 hc1 hc hq hfree P hqP hv
    refine ⟨AddMonoidAlgebra.single l (algebraMap _ (Localization.AtPrime P) y), u, hu, ?_⟩
    rw [stageChartBigPhi_single, stageChartPhi_algebraMap, ← e]
    calc algebraMap st.algebra (Localization.AtPrime q) x * st.stageChartPhi0 c hg q hg' u
        = algebraMap st.algebra (Localization.AtPrime q) x * st.stageChartPhi0 c hg q hg' u *
            (↑χ⁻¹ * ↑χ) := by rw [Units.inv_mul, mul_one]
      _ = _ := by ring
  have hadd : ∀ w w', E w → E w' → E (w + w') := by
    rintro w w' ⟨F, u, hu, e⟩ ⟨F', u', hu', e'⟩
    refine ⟨F * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) u') +
      F' * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) u), u * u',
      fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hu hu', ?_⟩
    simp only [RingHom.map_add, map_mul, stageChartBigPhi_const]
    rw [← e, ← e']
    ring
  have hzero : E 0 := ⟨0, 1, (Ideal.ne_top_iff_one P).1 Ideal.IsPrime.ne_top', by simp⟩
  rw [st.stageChart_sum_components b, RingHom.map_finsetSum]
  exact Finset.sum_induction _ E hadd hzero fun l _ =>
    hhom l _ (Laurent.monomial_isHomogeneousOfDegree _ _)

include hc in
theorem stageChartBigPhi_isLocalization :
    letI : Algebra (Laurent (Localization.AtPrime P) r) (Localization.AtPrime q) :=
      (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree).toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal (Localization.AtPrime q)).comap
      (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree)).primeCompl (Localization.AtPrime q) := by
  classical
  letI : Algebra (Laurent (Localization.AtPrime P) r) (Localization.AtPrime q) :=
    (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree).toAlgebra
  set Φ := st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree with hΦ
  have hC : ∀ y : blowUpChart (st.J (c • st.lam)) g,
      Φ (AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) y)) =
        st.stageChartPhi0 c hg q hg' y := st.stageChartBigPhi_const c hg q hg' P hqP hS2 hc1 hq hfree
  have hu0 : ∀ y : blowUpChart (st.J (c • st.lam)) g, y ∉ P →
      IsUnit (st.stageChartPhi0 c hg q hg' y) := fun y hy =>
    st.stageChartPhi0_isUnit c hg q hg' P hqP ⟨y, hy⟩
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    exact IsLocalRing.notMem_maximalIdeal.mp hF
  · intro z
    obtain ⟨⟨b, s⟩, hz⟩ := IsLocalization.surj q.primeCompl z
    obtain ⟨Fb, ub, hub, eb⟩ := st.stageChart_expr c hg q hg' P hqP hS2 hc1 hc hq hfree b
    obtain ⟨Fs, us, hus, es⟩ := st.stageChart_expr c hg q hg' P hqP hS2 hc1 hc hq hfree s
    have hunit : IsUnit (Φ (Fs * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) ub))) := by
      rw [map_mul, hC, ← es]
      exact ((IsLocalization.map_units (Localization.AtPrime q) s).mul (hu0 us hus)).mul (hu0 ub hub)
    refine ⟨(Fb * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) us),
      ⟨Fs * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) ub),
        fun h => (IsLocalRing.notMem_maximalIdeal.mpr hunit) h⟩), ?_⟩
    change z * Φ (Fs * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) ub)) =
      Φ (Fb * AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) us))
    rw [map_mul, map_mul, hC, hC, ← es, ← eb, ← hz]
    ring
  · intro a b hab
    change Φ a = Φ b at hab
    set F := a - b with hFdef
    have hF : Φ F = 0 := by rw [hFdef, RingHom.map_sub, hab, sub_self]
    set S := F.coeff.support
    have hdec := stageChart_laurent_sum F
    have hsum : ∑ l ∈ S, Φ (AddMonoidAlgebra.single l (F.coeff l)) = 0 := by
      rw [← RingHom.map_finsetSum, ← hdec, hF]
    have hzero := st.stageChartHom_sum_eq_zero q hq.2.1
      (fun l => Φ (AddMonoidAlgebra.single l (F.coeff l)))
      (fun l _ => st.stageChartBigPhi_single_hom c hg q hg' P hqP hS2 hc1 hq hfree l _) hsum
    have hker : ∀ l ∈ S, ∃ v : blowUpChart (st.J (c • st.lam)) g, v ∉ P ∧
        algebraMap _ (Localization.AtPrime P) v * F.coeff l = 0 := by
      intro l hl
      have h1 := hzero l hl
      rw [stageChartBigPhi_single] at h1
      have h2 : st.stageChartPhi c hg q hg' P hqP (F.coeff l) = 0 := (Units.mul_left_eq_zero _).mp h1
      obtain ⟨⟨y, w⟩, hyw⟩ := IsLocalization.mk'_surjective P.primeCompl (F.coeff l)
      have h0 : st.stageChartPhi0 c hg q hg' y = 0 := by
        rw [← st.stageChartPhi_mk'_mul c hg q hg' P hqP y w]
        simp only at hyw
        rw [hyw, h2, zero_mul]
      obtain ⟨v, hv, hvy⟩ := st.stageChartPhi0_eq_zero c hg q hg' hS2 hc1 hc hq hfree P hqP h0
      refine ⟨v, hv, ?_⟩
      simp only at hyw
      rw [← hyw, IsLocalization.mul_mk'_eq_mk'_of_mul, hvy, IsLocalization.mk'_zero]
    choose! v hv hvF using hker
    have hV : ∏ l ∈ S, v l ∉ P := by
      intro h
      obtain ⟨l, hl, hlP⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact hv l hl hlP
    refine ⟨⟨AddMonoidAlgebra.single 0 (algebraMap _ (Localization.AtPrime P) (∏ l ∈ S, v l)), ?_⟩, ?_⟩
    · intro h
      apply IsLocalRing.notMem_maximalIdeal.mpr (hu0 _ hV)
      rw [← hC]
      exact h
    · simp only
      rw [← sub_eq_zero, ← mul_sub, ← hFdef, hdec, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro l hl
      rw [AddMonoidAlgebra.single_mul_single, zero_add, ← Finset.mul_prod_erase S v hl, map_mul,
        mul_comm (algebraMap _ _ (v l)), mul_assoc, hvF l hl, mul_zero, AddMonoidAlgebra.single_zero]

include hS2 hc1 hc hq hfree in
theorem stageChartPhi_flat : (st.stageChartPhi c hg q hg' P hqP).Flat := by
  have e : st.stageChartPhi c hg q hg' P hqP =
      (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree).comp
        (algebraMap (Localization.AtPrime P) (Laurent (Localization.AtPrime P) r)) := by
    ext a
    rw [RingHom.comp_apply, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, stageChartBigPhi_single, ofAdd_zero, map_one,
      Units.val_one, mul_one]
  rw [e]
  have hfr : Module.Free (Localization.AtPrime P) (Laurent (Localization.AtPrime P) r) :=
    Module.Free.of_basis (AddMonoidAlgebra.basis (Fin r → ℤ) (Localization.AtPrime P))
  refine RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (@Module.Flat.of_free _ _ _ _ _ hfr)) ?_
  have hloc := st.stageChartBigPhi_isLocalization c hg q hg' P hqP hS2 hc1 hc hq hfree
  letI : Algebra (Laurent (Localization.AtPrime P) r) (Localization.AtPrime q) :=
    (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree).toAlgebra
  exact IsLocalization.flat (Localization.AtPrime q) ((IsLocalRing.maximalIdeal (Localization.AtPrime q)).comap
      (st.stageChartBigPhi c hg q hg' P hqP hS2 hc1 hq hfree)).primeCompl

end Laurent

theorem stageChart_good_of_nsmul (hS2 : st.S2) (hc1 : 1 ≤ c) (Q : Ideal st.algebra) [Q.IsPrime]
    (h : c • st.lam ∈ degreeSet Q) : IsGoodPrime st.lam Q := by
  by_contra hbad
  obtain ⟨φ, hφ, hφl⟩ := (hS2 Q inferInstance).2 hbad
  have h1 := hφ _ h
  rw [map_nsmul, nsmul_eq_mul] at h1
  have : (1 : ℤ) ≤ c := by exact_mod_cast hc1
  nlinarith

theorem stageChart_zero_mem (a : R) : a ∈ st.J ((0 * c) • st.lam) := by
  rw [zero_mul, zero_smul, st.J_eq_top 0 le_rfl]
  trivial

theorem stageChart_algebraMap_eq_monomial (a : R) :
    algebraMap R st.algebra a = st.stageChartMonomial ((0 * c) • st.lam) (st.stageChart_zero_mem c a) := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  change _ = AddMonoidAlgebra.single _ a
  rw [zero_mul, zero_smul]

theorem stageChart_algebraMap_chart (a : R) :
    ((algebraMap R (blowUpChart (st.J (c • st.lam)) g) a : blowUpChart (st.J (c • st.lam)) g) :
        Localization.Away g) =
      IsLocalization.mk' (Localization.Away g) a (⟨g ^ 0, 0, rfl⟩ : Submonoid.powers g) := by
  rw [show (⟨g ^ 0, 0, rfl⟩ : Submonoid.powers g) = 1 from Subtype.ext (pow_zero g),
    IsLocalization.mk'_one]
  rfl

theorem stageChart_comap_eq_of_liesOver (q' : Ideal st.algebra)
    (P' : Ideal (blowUpChart (st.J (c • st.lam)) g)) (h : st.StageChartLiesOver c g q' P') :
    q'.comap (algebraMap R st.algebra) =
      P'.comap (algebraMap R (blowUpChart (st.J (c • st.lam)) g)) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, st.stageChart_algebraMap_eq_monomial c a]
  exact h 0 a _ _ (st.stageChart_algebraMap_chart c a)

theorem stageChartPhi0_algebraMap_base (q : Ideal st.algebra) [q.IsPrime]
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (a : R) :
    st.stageChartPhi0 c hg q hg' (algebraMap R _ a) =
      algebraMap st.algebra (Localization.AtPrime q) (algebraMap R st.algebra a) := by
  have h := st.stageChartPhi0_of_psi c hg q hg'
    (st.stageChartPsi_mul_pow c hg _ 0 (st.stageChart_zero_mem c a) (st.stageChart_algebraMap_chart c a))
  rw [pow_zero, mul_one] at h
  rw [h, st.stageChart_algebraMap_eq_monomial c a]

theorem stageChart_comap_map_of_flat {A O : Type*} [CommRing A] [CommRing O] [IsLocalRing A]
    [IsLocalRing O] (φ : A →+* O) [IsLocalHom φ] (hφ : φ.Flat) (I : Ideal A) :
    (I.map φ).comap φ = I := by
  letI : Algebra A O := φ.toAlgebra
  have : Module.Flat A O := hφ
  have : IsLocalHom (algebraMap A O) := ‹IsLocalHom φ›
  have : Module.FaithfullyFlat A O := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

end ChartAux

end AffineStage

section HomogeneousParameters

open IsLocalRing

theorem AffineStage.stageChartParams_le_span (st : AffineStage R r) {q : Ideal st.algebra}
    (hhom : IsHomogeneousIdealOf q) :
    q ≤ Ideal.span {x | x ∈ q ∧ (x : Laurent R r).IsHomogeneous} := by
  classical
  intro x hx
  have hx' : x = ∑ l ∈ (x : Laurent R r).coeff.support,
      (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded _ x.2 l⟩ : st.algebra) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Laurent.component, Laurent.monomial]
    exact (AddMonoidAlgebra.sum_coeff_single _).symm
  rw [hx']
  exact Ideal.sum_mem _ fun l _ => Ideal.subset_span
    ⟨hhom _ hx l _, l, Laurent.monomial_isHomogeneousOfDegree _ _⟩

theorem stageChartParams_span_eq_top_iff {B : Type*} [CommRing B] [IsLocalRing B]
    (s : Set (maximalIdeal B)) :
    Submodule.span B s = ⊤ ↔ Ideal.span (Subtype.val '' s) = maximalIdeal B := by
  constructor
  · intro h
    have h' := congrArg (Submodule.map (maximalIdeal B).subtype) h
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h'
    exact h'
  · intro h
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal B))
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    exact h

end HomogeneousParameters

section TauFree

open IsLocalRing

theorem stageChartTauFree_prod_tau :
    (∏ j : Fin r, Laurent.tau j : Laurent R r) = Laurent.monomial (fun _ => 1) 1 := by
  simp only [Laurent.tau, Laurent.monomial]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  exact Finset.univ_sum_single (fun _ : Fin r => (1 : ℤ))

theorem stageChartTauFree_monomial_mul_neg (l : Fin r → ℤ) :
    (Laurent.monomial l 1 : Laurent R r) * Laurent.monomial (-l) 1 = 1 := by
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

theorem stageChartTauFree_monomial_eq (l : Fin r → ℤ) (a : R) :
    (Laurent.monomial l a : Laurent R r) = algebraMap R (Laurent R r) a * Laurent.monomial l 1 := by
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coe_algebraMap]

theorem stageChartTauFree_algebraMap_eq (l : Fin r → ℤ) (a : R) :
    algebraMap R (Laurent R r) a = Laurent.monomial l a * Laurent.monomial (-l) 1 := by
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coe_algebraMap]

def AffineStage.stageChartTauFreeProd (st : AffineStage R r) : st.algebra :=
  ∏ j, st.tauElem j

theorem AffineStage.stageChartTauFree_coe_prod (st : AffineStage R r) :
    algebraMap st.algebra (Laurent R r) st.stageChartTauFreeProd = Laurent.monomial (fun _ => 1) 1 := by
  rw [AffineStage.stageChartTauFreeProd, map_prod]
  exact stageChartTauFree_prod_tau

theorem AffineStage.stageChartTauFree_isLocalization (st : AffineStage R r) :
    IsLocalization.Away st.stageChartTauFreeProd (Laurent R r) := by
  classical
  have hpow : ∀ n : ℕ, algebraMap st.algebra (Laurent R r) (st.stageChartTauFreeProd ^ n) =
      Laurent.monomial (n • fun _ => (1 : ℤ)) 1 := by
    intro n
    rw [map_pow, st.stageChartTauFree_coe_prod, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [hpow]
    exact (Units.mkOfMulEqOne _ _ (stageChartTauFree_monomial_mul_neg _)).isUnit
  · intro t
    let N : ℕ := ∑ l ∈ t.coeff.support, ∑ i, (l i).natAbs
    have hs : t * Laurent.monomial (N • fun _ => (1 : ℤ)) 1 ∈ st.algebra := by
      intro m
      rw [Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      by_cases h0 : t.coeff (m + -(N • fun _ => (1 : ℤ))) = 0
      · rw [h0]
        exact Ideal.zero_mem _
      · have hmem : m + -(N • fun _ => (1 : ℤ)) ∈ t.coeff.support := Finsupp.mem_support_iff.2 h0
        have hm : 0 ≤ m := by
          intro i
          set l : Fin r → ℤ := m + -(N • fun _ => (1 : ℤ)) with hl
          have h1 : (l i).natAbs ≤ N :=
            (Finset.single_le_sum (f := fun i => (l i).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
              (Finset.single_le_sum (f := fun l : Fin r → ℤ => ∑ i, (l i).natAbs)
                (fun _ _ => Nat.zero_le _) hmem)
          have h2 : ((l i).natAbs : ℤ) ≤ N := by exact_mod_cast h1
          rw [Int.natCast_natAbs] at h2
          have h3 := neg_abs_le (l i)
          have h4 : l i = m i - N := by
            simp [hl, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, sub_eq_add_neg]
          show (0 : ℤ) ≤ m i
          linarith
        rw [st.J_eq_top m hm]
        trivial
    refine ⟨(⟨_, hs⟩, ⟨st.stageChartTauFreeProd ^ N, N, rfl⟩), ?_⟩
    simp only
    rw [hpow]
    rfl
  · intro x y h
    exact ⟨1, by simpa using Subtype.ext h⟩

theorem AffineStage.stageChartTauFree_coeff_mem (st : AffineStage R r) {q : Ideal st.algebra}
    (hhom : IsHomogeneousIdealOf q) (q' : Ideal (Laurent R r))
    (hq' : q.map (algebraMap st.algebra (Laurent R r)) ≤ q') {s : st.algebra} (hs : s ∈ q)
    (l : Fin r → ℤ) : algebraMap R (Laurent R r) ((s : Laurent R r).coeff l) ∈ q' := by
  have hc := st.algebra_isGraded _ s.2 l
  have h1 : (⟨_, hc⟩ : st.algebra) ∈ q := hhom _ hs l hc
  have h2 := hq' (Ideal.mem_map_of_mem (algebraMap st.algebra (Laurent R r)) h1)
  rw [stageChartTauFree_algebraMap_eq l]
  exact q'.mul_mem_right _ h2

theorem stageChartTauFree_mem_map (x : Ideal R) (t : Laurent R r)
    (ht : ∀ l, t.coeff l ∈ x) : t ∈ x.map (algebraMap R (Laurent R r)) := by
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single t, Finsupp.sum]
  refine Ideal.sum_mem _ fun l _ => ?_
  have h := stageChartTauFree_monomial_eq (r := r) l (t.coeff l)
  rw [Laurent.monomial] at h
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ht l))

end TauFree

variable [IsNoetherianRing R]

section HomogeneousParametersNoetherian

open IsLocalRing

theorem AffineStage.stageChartParams_exists (st : AffineStage R r) (hS1 : st.S1)
    (hS6 : st.S6) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) :
    ∃ (e : ℕ) (t : Fin e → st.algebra) (deg : Fin e → Fin r → ℤ),
      (∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (deg i)) ∧ (∀ i, t i ∈ q) ∧
      (∀ j, st.tauElem j ∈ q → ∃ i, t i = st.tauElem j) ∧
      Ideal.span (Set.range fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) = (e : WithBot ℕ∞) := by
  classical
  have := st.stageChart_isNoetherianRing_algebra hS1
  obtain ⟨hreg, hind⟩ := hS6 q hq
  have hmem : ∀ x ∈ q, algebraMap st.algebra (Localization.AtPrime q) x ∈
      maximalIdeal (Localization.AtPrime q) := fun x hx => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  let v : st.algebra → CotangentSpace (Localization.AtPrime q) := fun x =>
    if h : x ∈ q then (maximalIdeal (Localization.AtPrime q)).toCotangent ⟨_, hmem x h⟩ else 0
  have hv : ∀ x (h : x ∈ q), v x = (maximalIdeal (Localization.AtPrime q)).toCotangent ⟨_, hmem x h⟩ := fun x h => dif_pos h
  set H : Set st.algebra := {x | x ∈ q ∧ (x : Laurent R r).IsHomogeneous} with hH

  have hHspan : Submodule.span (ResidueField (Localization.AtPrime q)) (v '' H) = ⊤ := by
    let s1 : Set (maximalIdeal (Localization.AtPrime q)) := {y | ∃ x ∈ H, (y : Localization.AtPrime q) = algebraMap st.algebra (Localization.AtPrime q) x}
    have h1 : (maximalIdeal (Localization.AtPrime q)).toCotangent '' s1 = v '' H := by
      ext w
      constructor
      · rintro ⟨y, ⟨x, hxH, hyx⟩, rfl⟩
        refine ⟨x, hxH, ?_⟩
        rw [hv x hxH.1]
        congr 1
        exact Subtype.ext hyx.symm
      · rintro ⟨x, hxH, rfl⟩
        exact ⟨⟨_, hmem x hxH.1⟩, ⟨x, hxH, rfl⟩, (hv x hxH.1).symm⟩
    rw [← h1, CotangentSpace.span_image_eq_top_iff, stageChartParams_span_eq_top_iff]
    have h2 : Subtype.val '' s1 = algebraMap st.algebra (Localization.AtPrime q) '' H := by
      ext z
      constructor
      · rintro ⟨y, ⟨x, hxH, hyx⟩, rfl⟩
        exact ⟨x, hxH, hyx.symm⟩
      · rintro ⟨x, hxH, rfl⟩
        exact ⟨⟨_, hmem x hxH.1⟩, ⟨x, hxH, rfl⟩, rfl⟩
    rw [h2, ← Ideal.map_span, ← Localization.AtPrime.map_eq_maximalIdeal]
    congr 1
    exact le_antisymm (Ideal.span_le.2 fun x hx => hx.1) (st.stageChartParams_le_span hq.2.1)

  let g : {j : Fin r // st.tauElem j ∈ q} → CotangentSpace (Localization.AtPrime q) := fun i => v (st.tauElem i.1)
  have hg : LinearIndependent (ResidueField (Localization.AtPrime q)) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose a' ha' using fun i : {j : Fin r // st.tauElem j ∈ q} => residue_surjective (c i)
    let a : Fin r → Localization.AtPrime q := fun j => if h : st.tauElem j ∈ q then a' ⟨j, h⟩ else 0
    have hc1 : (∑ i : {j : Fin r // st.tauElem j ∈ q},
        (maximalIdeal (Localization.AtPrime q)).toCotangent (a' i • (⟨_, hmem _ i.2⟩ : maximalIdeal (Localization.AtPrime q)))) = ∑ i, c i • g i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← ha' i, ← ResidueField.algebraMap_eq, algebraMap_smul]
      show _ = a' i • v (st.tauElem i.1)
      rw [hv _ i.2]
    have hc2 : (maximalIdeal (Localization.AtPrime q)).toCotangent
        (∑ i : {j : Fin r // st.tauElem j ∈ q},
          a' i • (⟨_, hmem _ i.2⟩ : maximalIdeal (Localization.AtPrime q))) = 0 := by
      rw [← hc, ← hc1]
      exact map_sum (maximalIdeal (Localization.AtPrime q)).toCotangent.toAddMonoidHom _ _
    rw [Ideal.toCotangent_eq_zero] at hc2
    have he : (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
        a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) =
        ((∑ i : {j : Fin r // st.tauElem j ∈ q}, a' i • (⟨_, hmem _ i.2⟩ : maximalIdeal (Localization.AtPrime q)) : maximalIdeal (Localization.AtPrime q)) : Localization.AtPrime q) := by
      rw [AddSubmonoidClass.coe_finsetSum,
        Finset.sum_subtype (p := fun j => st.tauElem j ∈ q) _ (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, i.2]
    have hi := hind a (by rw [he]; exact hc2) i.1 i.2
    have hai : a i.1 = a' i := by simp [a, i.2]
    rw [hai] at hi
    rw [← ha' i, residue_eq_zero_iff]
    exact hi

  have hgi : Function.Injective g := hg.injective
  have hS0 : LinearIndepOn (ResidueField (Localization.AtPrime q)) id (Set.range g) :=
    (linearIndepOn_id_range_iff hgi).2 hg
  have hsub : Set.range g ⊆ v '' H := by
    rintro _ ⟨i, rfl⟩
    exact ⟨st.tauElem i.1, ⟨i.2, _, Laurent.monomial_isHomogeneousOfDegree (Pi.single i.1 1) (1 : R)⟩,
      rfl⟩
  set b := hS0.extend hsub with hb
  have hbsub : b ⊆ v '' H := hS0.extend_subset hsub
  have hSb : Set.range g ⊆ b := hS0.subset_extend hsub
  have hbspan : v '' H ⊆ Submodule.span (ResidueField (Localization.AtPrime q)) b :=
    hS0.subset_span_extend hsub
  have hbind : LinearIndepOn (ResidueField (Localization.AtPrime q)) id b :=
    hS0.linearIndepOn_extend hsub
  have hbtop : Submodule.span (ResidueField (Localization.AtPrime q)) b = ⊤ := by
    rw [eq_top_iff, ← hHspan]
    exact Submodule.span_le.2 hbspan
  have hrange : Set.range (fun x : b => id (x : CotangentSpace (Localization.AtPrime q))) = b := by
    ext w
    simp
  let bas : Module.Basis b (ResidueField (Localization.AtPrime q))
      (CotangentSpace (Localization.AtPrime q)) :=
    Module.Basis.mk hbind (by rw [hrange, hbtop])
  have : Finite b := Module.Finite.finite_basis bas

  have hpre : ∀ w ∈ b, ∃ x, (x ∈ q ∧ (x : Laurent R r).IsHomogeneous) ∧ v x = w ∧
      ((∃ j, st.tauElem j ∈ q ∧ v (st.tauElem j) = w) →
        ∃ j, x = st.tauElem j ∧ st.tauElem j ∈ q ∧ v (st.tauElem j) = w) := by
    intro w hw
    by_cases h : ∃ j, st.tauElem j ∈ q ∧ v (st.tauElem j) = w
    · obtain ⟨j, hj, hjw⟩ := h
      exact ⟨st.tauElem j, ⟨hj, _, Laurent.monomial_isHomogeneousOfDegree (Pi.single j 1) (1 : R)⟩,
        hjw, fun _ => ⟨j, rfl, hj, hjw⟩⟩
    · obtain ⟨x, hx, hxw⟩ := hbsub hw
      exact ⟨x, hx, hxw, fun h' => (h h').elim⟩
  choose pre hpreH hprev hpreτ using hpre
  let tb : b → st.algebra := fun w => pre w.1 w.2
  let eqv := Finite.equivFin b
  let t : Fin (Nat.card b) → st.algebra := fun i => tb (eqv.symm i)
  choose deg hdeg using fun i : Fin (Nat.card b) => (hpreH _ (eqv.symm i).2).2
  refine ⟨Nat.card b, t, deg, hdeg, fun i => (hpreH _ (eqv.symm i).2).1, ?_, ?_, ?_⟩
  · intro j hj
    have hwb : v (st.tauElem j) ∈ b := hSb ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨j', hx, hj', hj'w⟩ := hpreτ _ hwb ⟨j, hj, rfl⟩
    have hjj : j' = j := congrArg Subtype.val (hgi (a₁ := ⟨j', hj'⟩) (a₂ := ⟨j, hj⟩) hj'w)
    refine ⟨eqv ⟨_, hwb⟩, ?_⟩
    simp only [t, tb, Equiv.symm_apply_apply]
    rw [hx, hjj]
  · let s : Set (maximalIdeal (Localization.AtPrime q)) :=
      Set.range fun w : b => (⟨_, hmem _ (hpreH w.1 w.2).1⟩ : maximalIdeal (Localization.AtPrime q))
    have h1 : (maximalIdeal (Localization.AtPrime q)).toCotangent '' s = b := by
      ext w
      constructor
      · rintro ⟨_, ⟨w', rfl⟩, rfl⟩
        rw [← hv _ (hpreH w'.1 w'.2).1, hprev]
        exact w'.2
      · intro hw
        refine ⟨_, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
        rw [← hv _ (hpreH w hw).1, hprev]
    have h2 := (CotangentSpace.span_image_eq_top_iff (s := s)).1 (by rw [h1, hbtop])
    rw [stageChartParams_span_eq_top_iff] at h2
    rw [← h2]
    have h3 : (Set.range fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) =
        Set.range fun w : b => algebraMap st.algebra (Localization.AtPrime q) (tb w) :=
      eqv.symm.surjective.range_comp (fun w : b => algebraMap st.algebra (Localization.AtPrime q) (tb w))
    rw [h3, ← Set.range_comp]
    rfl
  · rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime q)).1 hreg,
      Module.finrank_eq_nat_card_basis bas]

end HomogeneousParametersNoetherian

section TauFreeNoetherian

open IsLocalRing

theorem AffineStage.stageChartTauFree_isRegular (st : AffineStage R r) (hS1 : st.S1)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    (hreg : IsRegularLocalRing (Localization.AtPrime q)) (hτ : ∀ j, st.tauElem j ∉ q) :
    IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap R st.algebra))) := by
  classical
  have := st.stageChart_isNoetherianRing_algebra hS1
  have := st.stageChartTauFree_isLocalization
  set x := q.comap (algebraMap R st.algebra) with hx
  have hu : st.stageChartTauFreeProd ∉ q := by
    intro h
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 h
    exact hτ j hj
  have hdisj : Disjoint ((Submonoid.powers st.stageChartTauFreeProd : Submonoid st.algebra) :
      Set st.algebra) (q : Set st.algebra) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hu (hqp.mem_of_pow_mem n hmem)
  set q' := q.map (algebraMap st.algebra (Laurent R r)) with hq'
  have hq'p : q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers st.stageChartTauFreeProd) _ q hqp hdisj
  have hcomap : q'.comap (algebraMap st.algebra (Laurent R r)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers st.stageChartTauFreeProd) _ hqp hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime q') q := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers st.stageChartTauFreeProd) (Localization.AtPrime q') q'
    convert this
    exact hcomap.symm
  let e : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (Localization.AtPrime q')).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime q') := IsRegularLocalRing.of_ringEquiv e
  have hxq' : q'.comap (algebraMap R (Laurent R r)) = x := by
    rw [hx, ← hcomap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]

  have hq'x : x.map (algebraMap R (Laurent R r)) = q' := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 hxq'.ge) fun t ht => ?_
    obtain ⟨⟨⟨s, hs⟩, ⟨m, hm⟩⟩, hts⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers st.stageChartTauFreeProd) _).1 ht
    have hunit : IsUnit (algebraMap st.algebra (Laurent R r) m) :=
      IsLocalization.map_units (Laurent R r) (⟨m, hm⟩ : Submonoid.powers st.stageChartTauFreeProd)
    have hsx : algebraMap st.algebra (Laurent R r) s ∈ x.map (algebraMap R (Laurent R r)) := by
      refine stageChartTauFree_mem_map x _ fun l => ?_
      rw [← hxq']
      exact st.stageChartTauFree_coeff_mem hq.2.1 q' le_rfl hs l
    obtain ⟨v, hv⟩ := hunit
    have : t = algebraMap st.algebra (Laurent R r) s * ↑v⁻¹ := by
      rw [← hts, ← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hsx
  have : q'.LiesOver x := ⟨hxq'.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver x q'
  have : IsScalarTower R (Localization.AtPrime x) (Localization.AtPrime q') := inferInstance
  have : IsLocalHom (algebraMap (Localization.AtPrime x) (Localization.AtPrime q')) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom x q' (algebraMap R (Laurent R r)) Ideal.LiesOver.over
  have hcomp : (algebraMap (Localization.AtPrime x) (Localization.AtPrime q')).comp
      (algebraMap R (Localization.AtPrime x)) =
      (algebraMap (Laurent R r) (Localization.AtPrime q')).comp (algebraMap R (Laurent R r)) := by
    ext a
    exact Localization.localRingHom_to_map x q' (algebraMap R (Laurent R r)) hxq'.symm a
  have hmax : (maximalIdeal (Localization.AtPrime x)).map
      (algebraMap (Localization.AtPrime x) (Localization.AtPrime q')) =
      maximalIdeal (Localization.AtPrime q') := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_map, hcomp, ← Ideal.map_map, hq'x]
  exact (isRegularLocalRing_iff_of_flat_map_maximalIdeal hmax).2 inferInstance

theorem AffineStage.stageChartTauFree_comap_mem (st : AffineStage R r) (hS1 : st.S1)
    (hS6 : st.S6) (II : Ideal R) (hS7 : st.S7 II) (Z : Set (Ideal R))
    (hZ : ∀ (x : Ideal R) [x.IsPrime],
      (x ∈ Z ↔ IsRegularLocalRing (Localization.AtPrime x) ∧ ¬ II ≤ x))
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) (hτ : ∀ j, st.tauElem j ∉ q) :
    q.comap (algebraMap R st.algebra) ∈ Z :=
  (hZ _).2 ⟨st.stageChartTauFree_isRegular hS1 q hq (hS6 q hq).1 hτ, hS7 q hq hτ⟩

end TauFreeNoetherian

theorem AffineStage.stageChart_exists_liesOver (st : AffineStage R r) (hS1 : st.S1)
    (hS2 : st.S2) (hS3 : st.S3) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [P.IsPrime] :
    ∃ q : Ideal st.algebra, st.IsPoint q ∧ st.stageChartMonomial (c • st.lam) hg ∉ q ∧
      st.StageChartLiesOver c g q P :=
  st.stageChart_exists_liesOver_aux c hg hS2 hc1 hc P

theorem AffineStage.stageChart_exists_homogeneous_not_mem (st : AffineStage R r) (hS2 : st.S2)
    (c : ℕ) (hc1 : 1 ≤ c) {g : R} (hg : g ∈ st.J (c • st.lam)) (q : Ideal st.algebra) (hq : st.IsPoint q)
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (hfree : degreeGroup q = ⊤)
    (l : Fin r → ℤ) :
    ∃ (n : ℕ) (s : st.algebra),
      (s : Laurent R r).IsHomogeneousOfDegree (l + (n * c) • st.lam) ∧ s ∉ q :=
  st.stageChart_exists_homogeneous_not_mem_aux c hg hS2 hc1 q hq hg' hfree l

theorem AffineStage.stageChart_localHom (st : AffineStage R r) (hS1 : st.S1) (hS2 : st.S2)
    (hS3 : st.S3) (hfree : st.IsFree) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [P.IsPrime] (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (hqP : st.StageChartLiesOver c g q P) :
    ∃ φ : Localization.AtPrime P →+* Localization.AtPrime q,
      IsLocalHom φ ∧ φ.Flat ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map φ =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      ∀ (l : Fin r → ℤ) (x : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree l →
        ∃ (z : blowUpChart (st.J (c • st.lam)) g) (u : (Localization.AtPrime q)ˣ),
          algebraMap st.algebra (Localization.AtPrime q) x =
              φ (algebraMap _ (Localization.AtPrime P) z) * u ∧
          ∀ (q' : Ideal st.algebra) (P' : Ideal (blowUpChart (st.J (c • st.lam)) g)),
            st.IsPoint q' → q' ≤ q → st.stageChartMonomial (c • st.lam) hg ∉ q' →
              P'.IsPrime → P' ≤ P → st.StageChartLiesOver c g q' P' → (x ∈ q' ↔ z ∈ P') := by
  have hfq := hfree q hq
  have hloc := st.stageChartPhi_isLocalHom c hg q hg' P hqP
  refine ⟨st.stageChartPhi c hg q hg' P hqP, hloc,
    st.stageChartPhi_flat c hg q hg' P hqP hS2 hc1 hc hq hfq, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap]
      intro hu
      exact ha (hloc.map_nonunit a hu)
    · rw [← span_homogeneous_eq_maximalIdeal st.algebra_isGraded q hq.2.1, Ideal.span_le]
      rintro _ ⟨h, hhq, ⟨l, hl⟩, rfl⟩
      obtain ⟨z, u, e, hz⟩ := st.stageChart_decomp c hg q hg' hS2 hc1 hc hq hfq l h hl
      have hzP : z ∈ P := (hz q P inferInstance le_rfl hqP).mp hhq
      rw [SetLike.mem_coe, e, ← st.stageChartPhi_algebraMap c hg q hg' P hqP]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P z).mpr hzP))
  · intro l x hx
    obtain ⟨z, u, e, hz⟩ := st.stageChart_decomp c hg q hg' hS2 hc1 hc hq hfq l x hx
    refine ⟨z, u, by rw [stageChartPhi_algebraMap]; exact e, ?_⟩
    intro q' P' hq' hle _ _ _ hq'P'
    exact hz q' P' hq'.1 hle hq'P'

theorem AffineStage.stageChart_homogeneous_parameters (st : AffineStage R r) (hS1 : st.S1)
    (hS6 : st.S6) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) :
    ∃ (e : ℕ) (t : Fin e → st.algebra) (deg : Fin e → Fin r → ℤ),
      (∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (deg i)) ∧ (∀ i, t i ∈ q) ∧
      (∀ j, st.tauElem j ∈ q → ∃ i, t i = st.tauElem j) ∧
      Ideal.span (Set.range fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) = (e : WithBot ℕ∞) :=
  st.stageChartParams_exists hS1 hS6 q hq

theorem AffineStage.stageChart_generization (st : AffineStage R r) (hS1 : st.S1) (hS2 : st.S2)
    (hS3 : st.S3) (hfree : st.IsFree) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [P.IsPrime] (q : Ideal st.algebra) (hq : st.IsPoint q)
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (hqP : st.StageChartLiesOver c g q P)
    (P' : Ideal (blowUpChart (st.J (c • st.lam)) g)) [P'.IsPrime] (hP' : P' ≤ P) :
    ∃ q' : Ideal st.algebra, st.IsPoint q' ∧ q' ≤ q ∧
      st.stageChartMonomial (c • st.lam) hg ∉ q' ∧ st.StageChartLiesOver c g q' P' ∧
      q'.comap (algebraMap R st.algebra) =
        P'.comap (algebraMap R (blowUpChart (st.J (c • st.lam)) g)) := by
  have : q.IsPrime := hq.1
  have hfq := hfree q hq
  have hloc := st.stageChartPhi_isLocalHom c hg q hg' P hqP
  letI : Algebra (Localization.AtPrime P) (Localization.AtPrime q) :=
    (st.stageChartPhi c hg q hg' P hqP).toAlgebra
  have hflat : Module.Flat (Localization.AtPrime P) (Localization.AtPrime q) :=
    st.stageChartPhi_flat c hg q hg' P hqP hS2 hc1 hc hq hfq
  have hdisj : Disjoint (P.primeCompl : Set (blowUpChart (st.J (c • st.lam)) g)) ↑P' :=
    Set.disjoint_left.mpr fun x hx hx' => hx (hP' hx')
  set p := P'.map (algebraMap _ (Localization.AtPrime P)) with hp
  have hpP : p.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ P' ‹_› hdisj
  have hpc : p.comap (algebraMap _ (Localization.AtPrime P)) = P' :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl _ ‹_› hdisj
  have hple : p ≤ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    IsLocalRing.le_maximalIdeal hpP.ne_top
  have hlo : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).LiesOver
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) := by
    constructor
    ext a
    change a ∈ IsLocalRing.maximalIdeal _ ↔ st.stageChartPhi c hg q hg' P hqP a ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, isUnit_map_iff]
  obtain ⟨Q', hQ'le, hQ'p, hQ'lo⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (IsLocalRing.maximalIdeal (Localization.AtPrime q)) hple
  have hQ'c : Q'.comap (st.stageChartPhi c hg q hg' P hqP) = p := (Ideal.over_def Q' p).symm
  set QB := Q'.comap (algebraMap st.algebra (Localization.AtPrime q)) with hQB
  have : QB.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hqp, hqh, hqd⟩ := homogeneousCore_isPrime st.algebra_isGraded QB
  have hgQ : st.stageChartMonomial (c • st.lam) hg ∉ QB := fun h =>
    hQ'p.ne_top (Ideal.eq_top_of_isUnit_mem _ h (st.stageChart_isUnit_gp c hg q hg'))
  have hmono : ∀ (l : Fin r → ℤ) (x : st.algebra), (x : Laurent R r).IsHomogeneousOfDegree l →
      (x ∈ homogeneousCore QB ↔ x ∈ QB) := fun l x hx =>
    ⟨fun h => homogeneousCore_le _ h, fun h => Ideal.subset_span ⟨h, l, hx⟩⟩
  have hlies : st.StageChartLiesOver c g (homogeneousCore QB) P' := by
    intro n h hm y hy
    rw [hmono _ _ (Laurent.monomial_isHomogeneousOfDegree _ _), hQB, Ideal.mem_comap,
      ← st.stageChartPhi0_of_psi c hg q hg' (st.stageChartPsi_mul_pow c hg y n hm hy),
      Ideal.mul_unit_mem_iff_mem _ ((st.stageChart_isUnit_gp c hg q hg').pow n),
      ← st.stageChartPhi_algebraMap c hg q hg' P hqP, ← Ideal.mem_comap, hQ'c, ← Ideal.mem_comap, hpc]
  refine ⟨homogeneousCore QB, ⟨hqp, hqh, ?_⟩, ?_, fun h => hgQ (homogeneousCore_le _ h), hlies,
    st.stageChart_comap_eq_of_liesOver c _ _ hlies⟩
  · apply st.stageChart_good_of_nsmul c hS2 hc1
    rw [hqd]
    exact ⟨_, Laurent.monomial_isHomogeneousOfDegree (c • st.lam) g, hgQ⟩
  · intro x hx
    have h1 := homogeneousCore_le _ hx
    rw [hQB, Ideal.mem_comap] at h1
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q x).mp (hQ'le h1)

theorem AffineStage.stageChart_comap_mem_of_tau_not_mem (st : AffineStage R r) (hS1 : st.S1)
    (hS6 : st.S6) (II : Ideal R) (hS7 : st.S7 II) (Z : Set (Ideal R))
    (hZ : ∀ (x : Ideal R) [x.IsPrime],
      (x ∈ Z ↔ IsRegularLocalRing (Localization.AtPrime x) ∧ ¬ II ≤ x))
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) (hτ : ∀ j, st.tauElem j ∉ q) :
    q.comap (algebraMap R st.algebra) ∈ Z :=
  st.stageChartTauFree_comap_mem hS1 hS6 II hS7 Z hZ q hq hτ

theorem AffineStage.stageChart_principal_local (st : AffineStage R r) (hS1 : st.S1)
    (hS2 : st.S2) (hS3 : st.S3) (II : Ideal R) (hS7 : st.S7 II) (hS8 : st.S8 II)
    (hfree : st.IsFree) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [P.IsPrime] :
    ∃ g₀ : R,
      (II.map (algebraMap R (blowUpChart (st.J (c • st.lam)) g))).map
          (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {(algebraMap _ (Localization.AtPrime P)
          (algebraMap R (blowUpChart (st.J (c • st.lam)) g) g₀))} ∧
      algebraMap _ (Localization.AtPrime P) (algebraMap R (blowUpChart (st.J (c • st.lam)) g) g₀)
        ∈ nonZeroDivisors (Localization.AtPrime P) := by
  obtain ⟨q, hq, hg', hqP⟩ := st.stageChart_exists_liesOver_aux c hg hS2 hc1 hc P
  have : q.IsPrime := hq.1
  have hfq := hfree q hq
  obtain ⟨g₀, hg₀, hS8q⟩ := hS8 q hq
  set φ := st.stageChartPhi c hg q hg' P hqP with hφ
  set ρ : R →+* Localization.AtPrime P :=
    (algebraMap (blowUpChart (st.J (c • st.lam)) g) (Localization.AtPrime P)).comp
      (algebraMap R (blowUpChart (st.J (c • st.lam)) g)) with hρ
  have hφρ : ∀ a : R, φ (ρ a) =
      algebraMap st.algebra (Localization.AtPrime q) (algebraMap R st.algebra a) := by
    intro a
    rw [hρ, RingHom.comp_apply, hφ, stageChartPhi_algebraMap, stageChartPhi0_algebraMap_base]
  have hloc : IsLocalHom φ := st.stageChartPhi_isLocalHom c hg q hg' P hqP
  have hcm := stageChart_comap_map_of_flat φ (st.stageChartPhi_flat c hg q hg' P hqP hS2 hc1 hc hq hfq)
  have hmem : ∀ a ∈ II, ρ a ∈ Ideal.span {ρ g₀} := by
    intro a ha
    obtain ⟨l, s, h, hs, hh, hsq, e⟩ := hS8q a ha
    obtain ⟨zs, us, es, hzs⟩ := st.stageChart_decomp c hg q hg' hS2 hc1 hc hq hfq l s hs
    obtain ⟨zh, uh, eh, -⟩ := st.stageChart_decomp c hg q hg' hS2 hc1 hc hq hfq l h hh
    have hzsP : zs ∉ P := fun hz => hsq ((hzs q P inferInstance le_rfl hqP).mpr hz)
    have key : φ (algebraMap _ _ zs * ρ a) * ↑us = φ (algebraMap _ _ zh * ρ g₀) * ↑uh := by
      have := congrArg (algebraMap st.algebra (Localization.AtPrime q)) e
      rw [map_mul, map_mul, es, eh] at this
      rw [map_mul, map_mul, stageChartPhi_algebraMap, stageChartPhi_algebraMap, hφρ, hφρ]
      linear_combination this
    have key2 := (Units.eq_mul_inv_iff_mul_eq us).mpr key
    have hin : algebraMap _ (Localization.AtPrime P) zs * ρ a ∈ Ideal.span {ρ g₀} := by
      rw [← hcm (Ideal.span {ρ g₀}), Ideal.mem_comap, key2]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_))
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact (Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units (Localization.AtPrime P) (⟨zs, hzsP⟩ : P.primeCompl))).mp hin
  have hmain : (II.map (algebraMap R (blowUpChart (st.J (c • st.lam)) g))).map
      (algebraMap _ (Localization.AtPrime P)) = Ideal.span {ρ g₀} := by
    rw [Ideal.map_map]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact hmem a ha
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hg₀
  refine ⟨g₀, hmain, ?_⟩

  have hdomO : IsDomain (Localization.AtPrime q) := st.isDomain_localization hS3 q hq.2.2
  have hinj : Function.Injective φ := by
    refine (RingHom.injective_iff_map_eq_zero φ).2 fun a ha => ?_
    have := hcm ⊥
    rw [Ideal.map_bot] at this
    rw [← Ideal.mem_bot, ← this, Ideal.mem_comap, ha]
    exact Ideal.zero_mem _
  have hdomA : IsDomain (Localization.AtPrime P) := Function.Injective.isDomain φ hinj
  set P' := (⊥ : Ideal (Localization.AtPrime P)).comap
    (algebraMap (blowUpChart (st.J (c • st.lam)) g) (Localization.AtPrime P)) with hP'
  have hP'p : P'.IsPrime := Ideal.comap_isPrime _ _
  have hP'P : P' ≤ P := by
    intro y hy
    rw [hP', Ideal.mem_comap, Ideal.mem_bot] at hy
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P y, hy]
    exact Ideal.zero_mem _
  obtain ⟨q', hq', hle, hg'', hq'P', hcomap⟩ := st.stageChart_generization hS1 hS2 hS3
    hfree c hc1 hc hg P q hq hg' hqP P' hP'P
  have hτ : ∀ j, st.tauElem j ∉ q' := by
    intro j hj
    obtain ⟨z, u, e, hz⟩ := st.stageChart_decomp c hg q hg' hS2 hc1 hc hq hfq (Pi.single j 1)
      (st.tauElem j) (Laurent.monomial_isHomogeneousOfDegree _ _)
    have hzP' : z ∈ P' := (hz q' P' hq'.1 hle hq'P').mp hj
    rw [hP', Ideal.mem_comap, Ideal.mem_bot] at hzP'
    rw [← st.stageChartPhi_algebraMap c hg q hg' P hqP, hzP', map_zero, zero_mul] at e
    obtain ⟨⟨s, hs⟩, hsτ⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).mp e
    apply hs
    have h0 : (s : Laurent R r) * ((st.tauElem j : st.algebra) : Laurent R r) = 0 := by
      have := congrArg Subtype.val hsτ
      simpa using this
    change (s : Laurent R r) * Laurent.tau j = 0 at h0
    have h1 : (s : Laurent R r) = 0 := by
      have := congrArg (· * AddMonoidAlgebra.single (-Pi.single j 1) (1 : R)) h0
      simp only [zero_mul, Laurent.tau, Laurent.monomial, mul_assoc,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one] at this
      rw [← AddMonoidAlgebra.one_def, mul_one] at this
      exact this
    have h2 : s = 0 := Subtype.ext h1
    rw [h2]
    exact Ideal.zero_mem _
  have h7 := hS7 q' hq' hτ
  rw [hcomap] at h7
  obtain ⟨a, ha, haP'⟩ := SetLike.not_le_iff_exists.mp h7
  have hρa : ρ a ≠ 0 := by
    intro h0
    apply haP'
    rw [Ideal.mem_comap, hP', Ideal.mem_comap, Ideal.mem_bot]
    exact h0
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  apply hρa
  have := hmem a ha
  change ρ g₀ = 0 at h0
  rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
  exact this

end LargeCharacteristic
