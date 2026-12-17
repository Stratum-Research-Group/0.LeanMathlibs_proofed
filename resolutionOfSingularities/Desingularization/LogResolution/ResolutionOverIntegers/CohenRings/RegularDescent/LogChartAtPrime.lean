import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartFromLocalTilt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace LogChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization IsLocalRing

def HasLogChartAtPrime (p : ℕ) {A : Type u} [CommRing A] (q : Ideal A) {r : ℕ} (x : Fin r → A) (α : Fin r → ℕ) (g1 : A) : Prop :=
  ∃ h : A, h ∉ q ∧ ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away h B],
    ∃ (n : ℕ) (α' : Fin n → ℕ) (tA : Fin n → B) (g : B)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {monomial tA α'}),
      monomial tA α' = algebraMap A B (monomial x α) ∧ (p : B) = monomial tA α' * g ∧ IsSMulRegular B (monomial tA α') ∧
      IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i)) ∧
      g = algebraMap A B g1 ∧
      ∃ ρ : Fin n → Fin r, (∀ i, α' i ≠ 0 → tA i = algebraMap A B (x (ρ i))) ∧
        ∀ i i', α' i ≠ 0 → α' i' ≠ 0 → ρ i = ρ i' → i = i'

def LogChartExistsOverBase (p : ℕ) (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (q : Ideal A) [q.IsPrime]
    (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    (r : ℕ) (x : Fin r → A) (α : Fin r → ℕ) (g1 : A),
    (∃ i, α i ≠ 0) → (p : A) = monomial x α * g1 →
    (∀ a : k, ¬ IsUnit a → algebraMap A R0 (algebraMap k A a) ∈ Ideal.span {algebraMap A R0 (monomial x α)}) →
    (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0 →
    ringKrullDim R0 = r → HasLogChartAtPrime p q x α g1

variable {p : ℕ} [Fact p.Prime]

theorem mem_prime_of_span_eq_nonunits {A : Type u} [CommRing A] (q : Ideal A) [q.IsPrime] (R0 : Type u) [CommRing R0] [Algebra A R0]
    [IsLocalization.AtPrime R0 q] {r : ℕ} (x : Fin r → A)
    (hrsop : (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0) (i : Fin r) : x i ∈ q := by
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  have h1 : algebraMap A R0 (x i) ∈ (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) :=
    Ideal.subset_span ⟨i, rfl⟩
  rw [hrsop] at h1
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q (x i)).1 ((mem_maximalIdeal _).2 h1)

theorem hasLogChartAtPrime_of_quotientEquiv (hK2 : PBasisOfRegularLocalRing.{u} p) (hN : PBasisSpreadsOut.{u} p) (κ : Type u) [Field κ] [CharP κ p] (hκ : (frobenius κ p).Finite)
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] (q : Ideal A) [q.IsPrime]
    (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    {r : ℕ} (x : Fin r → A) (α : Fin r → ℕ) (g1 : A) (hα : ∃ i, α i ≠ 0) (hpg : (p : A) = monomial x α * g1)
    (hrsop : (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0)
    (hdimR : ringKrullDim R0 = r) (h0 : A) (hh0 : h0 ∉ q)
    (Rb : Type u) [CommRing Rb] [Algebra κ Rb] [Algebra.FiniteType κ Rb] (X : Fin r → Rb)
    (eb0 : Rb ⧸ Ideal.span {monomial X α} ≃+*
      Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (monomial x α)})
    (hXr : IsSMulRegular Rb (monomial X α))
    (heb0 : ∀ i, eb0 (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) (x i))) :
    HasLogChartAtPrime p q x α g1 := by
  classical
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  have hxq : ∀ i, x i ∈ q := mem_prime_of_span_eq_nonunits q R0 x hrsop
  haveI : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing κ Rb
  have hXnzd := mem_nonZeroDivisors_of_isSMulRegular hXr
  let B0 := Localization.Away h0
  have hpow : Submonoid.powers h0 ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hh0 (h ▸ q.zero_mem))
  haveI : IsDomain B0 := IsLocalization.isDomain_localization hpow
  haveI : IsNoetherianRing B0 := IsLocalization.isNoetherianRing (Submonoid.powers h0) B0 inferInstance
  have hdisj : Disjoint (Submonoid.powers h0 : Set A) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh0 (Ideal.IsPrime.mem_of_pow_mem ‹_› k hk)
  obtain ⟨Q0, hQ0def⟩ : ∃ Q0 : Ideal B0, Q0 = q.map (algebraMap A B0) := ⟨_, rfl⟩
  haveI hQ0 : Q0.IsPrime := hQ0def ▸ IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h0) B0 q ‹_› hdisj
  have hQ0u : Q0.comap (algebraMap A B0) = q := by
    rw [hQ0def]; exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h0) B0 ‹_› hdisj
  let xS : Fin r → B0 := fun i => algebraMap A B0 (x i)
  have hxSm : monomial xS α = algebraMap A B0 (monomial x α) := (map_monomial _ x α).symm
  have hxne := monomial_ne_zero q R0 x α hrsop hdimR
  have hreg : monomial xS α ∈ nonZeroDivisors B0 := by
    rw [hxSm, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h => hxne ((IsLocalization.injective B0 hpow) (by rw [h, map_zero]))
  have hxQ : ∀ i, xS i ∈ Q0 := fun i => hQ0def ▸ Ideal.mem_map_of_mem _ (hxq i)
  have hht : Q0.height = r := by
    have h1 : (Q0.comap (algebraMap A B0)).height = Q0.height :=
      IsLocalization.height_under (Submonoid.powers h0) Q0
    rw [← h1, hQ0u]
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height q R0
    rw [hdimR] at h2
    exact_mod_cast h2.symm
  have hspan : ∀ y : A, algebraMap A R0 y ∈ maximalIdeal R0 →
      algebraMap A R0 y ∈ (Ideal.span (Set.range x)).map (algebraMap A R0) := by
    intro y hy
    rw [Ideal.map_span, ← Set.range_comp]
    have h1 : algebraMap A R0 y ∈ (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) := by
      rw [hrsop]; exact (mem_maximalIdeal _).1 hy
    exact h1
  have hgen : ∀ y ∈ Q0, ∃ v ∉ Q0, v * y ∈ Ideal.span (Set.range xS) := by
    intro y hy
    rw [hQ0def] at hy
    obtain ⟨⟨a, sp⟩, hya⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h0) B0).1 hy
    have ha' := hspan a ((IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q a).2 a.2)
    obtain ⟨⟨i0, u⟩, hua⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R0).1 ha'
    have h0' : algebraMap A R0 ((a : A) * u - i0) = 0 := by rw [map_sub, map_mul, hua, sub_self]
    obtain ⟨m', hm0⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl R0 _).1 h0'
    have hMulMemSpan : ((m' : A) * u) * a ∈ Ideal.span (Set.range x) := by
      have : ((m' : A) * u) * a = (m' : A) * i0 := by linear_combination hm0
      rw [this]; exact Ideal.mul_mem_left _ _ i0.2
    have hmu : (m' : A) * u ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim m'.2 u.2
    refine ⟨algebraMap A B0 ((m' : A) * u), fun h => hmu ?_, ?_⟩
    · have h' : (m' : A) * u ∈ Q0.comap (algebraMap A B0) := h
      rwa [hQ0u] at h'
    · have hsu : IsUnit (algebraMap A B0 (sp : A)) := IsLocalization.map_units B0 sp
      have h1 : algebraMap A B0 ((m' : A) * u) * y * algebraMap A B0 (sp : A) ∈ Ideal.span (Set.range xS) := by
        rw [mul_assoc, hya, ← map_mul]
        have := Ideal.mem_map_of_mem (algebraMap A B0) hMulMemSpan
        rw [Ideal.map_span, ← Set.range_comp] at this
        exact this
      have h2 : algebraMap A B0 ((m' : A) * u) * y =
          algebraMap A B0 ((m' : A) * u) * y * algebraMap A B0 (sp : A) * ((hsu.unit⁻¹ : B0ˣ) : B0) := by
        rw [mul_assoc _ (algebraMap A B0 (sp : A)), IsUnit.mul_val_inv, mul_one]
      rw [h2]; exact Ideal.mul_mem_right _ _ h1
  obtain ⟨c, W, g, hg, hpb⟩ := exists_isPBasisOfRing_away_append p hK2 hN κ hκ xS α hα hreg Q0 hxQ hht hgen Rb X hXnzd
    (I := Ideal.span {algebraMap A B0 (monomial x α)}) (by rw [hxSm]) rfl eb0 (fun i => heb0 i)
  obtain ⟨a, ha, hE⟩ := exists_quotientEquiv_away h0 B0 (monomial x α) (monomial X α) eb0 g
  have haq : a ∉ q := fun h => hg (hQ0def ▸ ha q h)
  have hh0a : h0 * a ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hh0 haq
  refine ⟨h0 * a, hh0a, ?_⟩
  intro B _ _ _
  obtain ⟨E, hEp⟩ := hE B
  let Rb1 := Localization.Away g
  haveI : IsNoetherianRing Rb1 := IsLocalization.isNoetherianRing (Submonoid.powers g) Rb1 inferInstance
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers (h0 * a)) B inferInstance
  have hpowB : Submonoid.powers (h0 * a) ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hh0a (h ▸ q.zero_mem))
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hpowB
  have hdisjB : Disjoint (Submonoid.powers (h0 * a) : Set A) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh0a (Ideal.IsPrime.mem_of_pow_mem ‹_› k hk)
  have hqB := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (h0 * a)) B q ‹_› hdisjB
  have hI1 : Ideal.span {algebraMap A B (monomial x α)} ≠ ⊤ := by
    intro htop
    apply hqB.ne_top
    rw [eq_top_iff, ← htop, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (monomial_mem x α hα q hxq)
  haveI : Nontrivial Rb1 := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply (Ideal.Quotient.zero_ne_one_iff.2 hI1)
    rw [← map_zero E, ← map_one E]; congr 1; exact Subsingleton.elim _ _
  haveI : CharP Rb1 p := charP_of_algebra p (R := κ)
  have hne : algebraMap A B (monomial x α) ≠ 0 := fun h => hxne ((IsLocalization.injective B hpowB) (by rw [h, map_zero]))
  choose wA hwA using fun j => Ideal.Quotient.mk_surjective (E (Ideal.Quotient.mk _ (algebraMap Rb Rb1 (W j))))
  let tA : Fin (r + c) → B := Fin.append (fun i => algebraMap A B (x i)) wA
  let α' : Fin (r + c) → ℕ := Fin.append α (fun _ => 0)
  let tb : Fin (r + c) → Rb1 := fun i => algebraMap Rb Rb1 (Fin.append X W i)
  have htA : monomial tA α' = algebraMap A B (monomial x α) := by
    rw [monomial_append_zero, map_monomial]
  have htb : monomial tb α' = algebraMap Rb Rb1 (monomial X α) := by
    have : tb = Fin.append (fun i => algebraMap Rb Rb1 (X i)) (fun j => algebraMap Rb Rb1 (W j)) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [tb]
    rw [this, monomial_append_zero, map_monomial]
  let ebF : Rb1 ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {monomial tA α'} :=
    (Ideal.quotEquivOfEq (by rw [htb])).trans (E.trans (Ideal.quotEquivOfEq (by rw [htA])))
  have hpB : (p : B) = monomial tA α' * algebraMap A B g1 := by rw [htA, ← map_mul, ← hpg, map_natCast]
  obtain ⟨i0, -⟩ := hα
  refine ⟨r + c, α', tA, algebraMap A B g1, Rb1, inferInstance, inferInstance, inferInstance, tb, ebF, htA, hpB,
    ?_, hpb, ?_, rfl, Fin.addCases (fun i => i) (fun _ => i0), ?_, ?_⟩
  · rw [htA]; intro y z hyz; exact mul_left_cancel₀ hne hyz
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [ebF, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, tb, tA, Fin.append_left]
      rw [hEp (X i) (x i) (heb0 i), Ideal.quotEquivOfEq_mk]
    · simp only [ebF, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, tb, tA, Fin.append_right]
      rw [← hwA j, Ideal.quotEquivOfEq_mk]
  · intro i hi
    refine Fin.addCases (motive := fun i => α' i ≠ 0 → tA i = algebraMap A B (x (Fin.addCases (fun i => i) (fun _ => i0) i)))
      (fun i _ => ?_) (fun j hj => ?_) i hi
    · simp [tA]
    · exact absurd (by simp [α']) hj
  · intro i i' hi hi' hρ
    revert hi hi' hρ
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> refine Fin.addCases (fun a' => ?_) (fun b' => ?_) i' <;>
      intro hi hi' hρ
    · simp only [Fin.addCases_left] at hρ; rw [hρ]
    · exact absurd (by simp [α']) hi'
    · exact absurd (by simp [α']) hi
    · exact absurd (by simp [α']) hi

end LogChart
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
