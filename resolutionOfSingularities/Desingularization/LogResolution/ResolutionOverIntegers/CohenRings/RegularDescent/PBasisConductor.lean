import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ResidueFieldPBasis
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open DirectSum

section

variable (p : ℕ) [hp : Fact p.Prime] {C : Type*} [CommRing C] {D : ℕ} (t : Fin D → C)

def pBasisSum (c : (Fin D → Fin p) → C) : C := ∑ a, c a ^ p * NilpotentLifting.monomial t a

theorem isPBasis_iff_existsUnique_pBasisSum : NilpotentLifting.IsPBasis p t ↔ ∀ z : C, ∃! c, z = pBasisSum p t c := Iff.rfl

theorem pBasisSum_zero : pBasisSum p t 0 = 0 := by
  simp [pBasisSum, zero_pow hp.out.ne_zero]

theorem pBasisSum_smul (r : C) (c : (Fin D → Fin p) → C) : pBasisSum p t (r • c) = r ^ p * pBasisSum p t c := by
  simp only [pBasisSum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum, mul_assoc]

theorem pBasisSum_map {C' : Type*} [CommRing C'] (f : C →+* C') (c : (Fin D → Fin p) → C) :
    pBasisSum p (fun i => f (t i)) (fun a => f (c a)) = f (pBasisSum p t c) := by
  simp only [pBasisSum, map_sum, map_mul, map_pow, NilpotentLifting.monomial, map_prod]

end

section

variable (p : ℕ) [hp : Fact p.Prime] {C : Type*} [CommRing C] [CharP C p] {D : ℕ} (t : Fin D → C)

theorem pBasisSum_add (c c' : (Fin D → Fin p) → C) : pBasisSum p t (c + c') = pBasisSum p t c + pBasisSum p t c' := by
  simp only [pBasisSum, Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib]

theorem pBasisSum_sub (c c' : (Fin D → Fin p) → C) : pBasisSum p t (c - c') = pBasisSum p t c - pBasisSum p t c' := by
  simp only [pBasisSum, Pi.sub_apply, sub_pow_char, sub_mul, Finset.sum_sub_distrib]

def conductorAt (y : C) : Ideal C where
  carrier := {a | ∃ c, a ^ p * y = pBasisSum p t c}
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [add_pow_char, add_mul, hc, hc', pBasisSum_add]⟩
  zero_mem' := ⟨0, by rw [zero_pow hp.out.ne_zero, zero_mul, pBasisSum_zero]⟩
  smul_mem' := by
    rintro r a ⟨c, hc⟩
    exact ⟨r • c, by rw [smul_eq_mul, mul_pow, mul_assoc, hc, pBasisSum_smul]⟩

def conductor : Ideal C := ⨅ y, conductorAt p t y

def imageMulPowSubmonoid (b : C) : AddSubmonoid C where
  carrier := {y | ∃ c, b ^ p * y = pBasisSum p t c}
  add_mem' := by
    rintro y y' ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [mul_add, hc, hc', pBasisSum_add]⟩
  zero_mem' := ⟨0, by rw [mul_zero, pBasisSum_zero]⟩

def pBasisKernel : Submodule C ((Fin D → Fin p) → C) where
  carrier := {c | pBasisSum p t c = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [pBasisSum_add, ha, hb, add_zero]
  zero_mem' := pBasisSum_zero p t
  smul_mem' := by
    intro r c hc
    simp only [Set.mem_setOf_eq] at *
    rw [pBasisSum_smul, hc, mul_zero]

theorem pBasisSum_injective_of_mem_annihilator (g : C) (hg : g ∈ (pBasisKernel p t).annihilator) {B : Type*} [CommRing B] [Algebra C B]
    [IsLocalization.Away g B] (c1 c2 : (Fin D → Fin p) → B)
    (h : pBasisSum p (fun i => algebraMap C B (t i)) c1 = pBasisSum p (fun i => algebraMap C B (t i)) c2) : c1 = c2 := by
  classical
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (M := Submonoid.powers g) (S := B)
    (fun a : (Fin D → Fin p) ⊕ (Fin D → Fin p) => Sum.elim c1 c2 a)
  choose u hu using hint
  have hbu : IsUnit (algebraMap C B b) := IsLocalization.map_units B (⟨b, hb⟩ : Submonoid.powers g)
  have e1 : (fun a => algebraMap C B (u (Sum.inl a))) = algebraMap C B b • c1 := by
    funext a; rw [hu (Sum.inl a)]; simp [Algebra.smul_def]
  have e2 : (fun a => algebraMap C B (u (Sum.inr a))) = algebraMap C B b • c2 := by
    funext a; rw [hu (Sum.inr a)]; simp [Algebra.smul_def]
  have h3 : algebraMap C B (pBasisSum p t (fun a => u (Sum.inl a)) - pBasisSum p t (fun a => u (Sum.inr a))) = 0 := by
    rw [map_sub, ← pBasisSum_map, ← pBasisSum_map, e1, e2, pBasisSum_smul, pBasisSum_smul, h, sub_self]
  rw [← pBasisSum_sub] at h3
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).1 h3
  have hker : m • ((fun a => u (Sum.inl a)) - (fun a => u (Sum.inr a))) ∈ pBasisKernel p t := by
    show pBasisSum p t _ = 0
    rw [pBasisSum_smul]
    have hp1 : m ^ p = m ^ (p - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [hp1, mul_assoc]
    have hm0' : m * pBasisSum p t ((fun a => u (Sum.inl a)) - fun a => u (Sum.inr a)) = 0 := hm0
    rw [hm0', mul_zero]
  have hann := Submodule.mem_annihilator.1 hg _ hker
  have hmu : IsUnit (algebraMap C B m) := IsLocalization.map_units B (⟨m, hm⟩ : Submonoid.powers g)
  have hgu : IsUnit (algebraMap C B g) := IsLocalization.Away.algebraMap_isUnit g
  funext a
  have h4 := congrFun hann a
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at h4
  have h5 := congrArg (algebraMap C B) h4
  rw [map_mul, map_mul, map_sub, map_zero, hu (Sum.inl a), hu (Sum.inr a)] at h5
  have h6 := (hgu.mul hmu).mul_right_eq_zero.1 (by rw [← mul_assoc] at h5; exact h5)
  rw [sub_eq_zero] at h6
  simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def] at h6
  exact hbu.mul_left_cancel h6

theorem pBasisSum_surjective_of_mem_conductor (g : C) (hg : g ∈ conductor p t) {B : Type*} [CommRing B] [Algebra C B]
    [IsLocalization.Away g B] (z : B) : ∃ c, z = pBasisSum p (fun i => algebraMap C B (t i)) c := by
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) z
  obtain ⟨k, hk⟩ := s.2
  have hgy : g ∈ conductorAt p t (y * g ^ (k * (p - 1))) := (Submodule.mem_iInf _).1 hg _
  obtain ⟨c, hc⟩ := hgy
  have hgu : IsUnit (algebraMap C B g) := IsLocalization.Away.algebraMap_isUnit g
  set G := algebraMap C B g with hG
  set gi : B := ((hgu.unit⁻¹ : Bˣ) : B) with hgi
  have hgiG : gi * G = 1 := IsUnit.val_inv_mul hgu
  refine ⟨gi ^ (k + 1) • (fun a => algebraMap C B (c a)), ?_⟩
  rw [pBasisSum_smul, pBasisSum_map, ← hc, IsLocalization.mk'_eq_iff_eq_mul, ← hk]
  have hN : p + k * (p - 1) + k = (k + 1) * p := by
    have h1 := hp.out.one_lt
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have e : (gi ^ (k + 1)) ^ p * algebraMap C B (g ^ p * (y * g ^ (k * (p - 1)))) * algebraMap C B (g ^ k) =
      algebraMap C B y * ((gi * G) ^ ((k + 1) * p)) := by
    rw [← hN, map_mul, map_mul, map_pow, map_pow, map_pow, ← hG, ← pow_mul, mul_pow, ← hN]
    ring
  rw [e, hgiG, one_pow, mul_one]

theorem isPBasis_away_of_mem_conductor_of_mem_annihilator (g : C) (hc : g ∈ conductor p t) (ha : g ∈ (pBasisKernel p t).annihilator) {B : Type*} [CommRing B]
    [Algebra C B] [IsLocalization.Away g B] : NilpotentLifting.IsPBasis p (fun i => algebraMap C B (t i)) := by
  intro z
  obtain ⟨c, hc'⟩ := pBasisSum_surjective_of_mem_conductor p t g hc z
  exact ⟨c, hc', fun c2 h2 => pBasisSum_injective_of_mem_annihilator p t g ha c2 c (h2.symm.trans hc')⟩

end

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
