import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatLocusOpen
universe u

section
variable {A : Type u} [CommRing A] {l : ℕ} (f : Fin l → A)

def trivialRelations (D : Type u) [CommRing D] [Algebra A D] : Submodule D (Fin l → D) :=
  Submodule.span D {v | ∃ c : Fin l → A, ∑ i, f i * c i = 0 ∧ v = fun i => algebraMap A D (c i)}

variable {f} {C D : Type u} [CommRing C] [Algebra A C] [CommRing D] [Algebra A D]

theorem mem_trivialRelations_iff {x : Fin l → D} : x ∈ trivialRelations f D ↔ Module.IsTrivialRelation f x := by
  constructor
  · intro h
    obtain ⟨n, y, g, e⟩ := Submodule.mem_span_set'.1 h
    choose c hc hg using fun j => (g j).2
    refine ⟨n, fun i j => c j i, y, fun i => ?_, hc⟩
    rw [← e, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hg j, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
  · rintro ⟨k, a, y, h1, h2⟩
    have : x = ∑ j, y j • fun i => algebraMap A D (a i j) := by
      ext i
      rw [h1 i, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => a i j, h2 j, rfl⟩)

theorem map_mem_trivialRelations (φ : C →ₐ[A] D) {x : Fin l → C} (h : x ∈ trivialRelations f C) :
    (fun i => φ (x i)) ∈ trivialRelations f D := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, hc, rfl⟩ := hv
    exact Submodule.subset_span ⟨c, hc, by simp⟩
  | zero =>
    convert (trivialRelations f D).zero_mem using 1
    ext i
    simp
  | add v w _ _ hv hw =>
    convert (trivialRelations f D).add_mem hv hw using 1
    ext i
    simp
  | smul a v _ hv =>
    convert (trivialRelations f D).smul_mem (φ a) hv using 1
    ext i
    simp

def IsLocalizationLike (φ : C →ₐ[A] D) : Prop :=
  (∀ d, ∃ c s, IsUnit (φ s) ∧ d * φ s = φ c) ∧ ∀ c, φ c = 0 → ∃ s, IsUnit (φ s) ∧ s * c = 0

theorem mem_trivialRelations_of_isLocalizationLike {φ : C →ₐ[A] D} (hφ : IsLocalizationLike φ)
    (h : ∀ x : Fin l → C, ∑ i, f i • x i = 0 → ∃ u, IsUnit (φ u) ∧ u • x ∈ trivialRelations f C)
    (x : Fin l → D) (hx : ∑ i, f i • x i = 0) : x ∈ trivialRelations f D := by
  classical
  choose c s hs e using fun i => hφ.1 (x i)
  let c' : Fin l → C := fun i => c i * ∏ j ∈ Finset.univ.erase i, s j
  have e' : ∀ i, φ (c' i) = φ (∏ j, s j) * x i := fun i => by
    rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i)]
    simp only [c', map_mul, ← e]
    ring
  obtain ⟨t, ht, h0⟩ := hφ.2 (∑ i, f i • c' i) (by
    simp only [map_sum, map_smul, e', ← mul_smul_comm, ← Finset.mul_sum, hx, mul_zero])
  obtain ⟨u, hu, h1⟩ := h (fun i => t * c' i)
    (by simp only [← mul_smul_comm, ← Finset.mul_sum, h0])
  have h2 := map_mem_trivialRelations φ h1
  have hU : IsUnit (φ u * φ t * φ (∏ j, s j)) :=
    (hu.mul ht).mul (by rw [map_prod]; exact IsUnit.prod_univ_iff.2 hs)
  obtain ⟨w, hw⟩ := hU.exists_left_inv
  have h3 := (trivialRelations f D).smul_mem w h2
  convert h3 using 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, e']
  linear_combination (-x i) * hw

theorem flat_of_forall_mem_trivialRelations
    (h : ∀ (l : ℕ) (f : Fin l → A) (x : Fin l → D), ∑ i, f i • x i = 0 → x ∈ trivialRelations f D) :
    Module.Flat A D :=
  Module.Flat.iff_forall_isTrivialRelation.2 fun hx => mem_trivialRelations_iff.1 (h _ _ _ hx)

theorem mem_trivialRelations_of_flat [Module.Flat A D] {x : Fin l → D} (hx : ∑ i, f i • x i = 0) : x ∈ trivialRelations f D :=
  mem_trivialRelations_iff.2 (Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx)

theorem exists_isUnit_smul_mem_trivialRelations {φ : C →ₐ[A] D} (hφ : IsLocalizationLike φ) {x : Fin l → C}
    (h : (fun i => φ (x i)) ∈ trivialRelations f D) :
    ∃ u, IsUnit (φ u) ∧ u • x ∈ trivialRelations f C := by
  classical
  have key : ∀ v ∈ trivialRelations f D, ∃ s w, IsUnit (φ s) ∧ w ∈ trivialRelations f C ∧ ∀ i, φ s * v i = φ (w i) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, hc, rfl⟩ := hv
      exact ⟨1, _, by simp, Submodule.subset_span ⟨c, hc, rfl⟩, by simp⟩
    | zero => exact ⟨1, 0, by simp, Submodule.zero_mem _, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨s, a, h1, h2, h3⟩ := hv
      obtain ⟨t, b, h4, h5, h6⟩ := hw
      refine ⟨s * t, t • a + s • b, by rw [map_mul]; exact h1.mul h4,
        add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h5), fun i => ?_⟩
      simp only [map_mul, map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h3, ← h6]
      ring
    | smul d v _ hv =>
      obtain ⟨s, a, h1, h2, h3⟩ := hv
      obtain ⟨c, t, h4, h5⟩ := hφ.1 d
      refine ⟨s * t, c • a, by rw [map_mul]; exact h1.mul h4, Submodule.smul_mem _ _ h2,
        fun i => ?_⟩
      simp only [map_mul, Pi.smul_apply, smul_eq_mul, ← h3, ← h5]
      ring
  obtain ⟨s, w, h1, h2, h3⟩ := key _ h
  choose t ht h0 using fun i => hφ.2 (s * x i - w i) (by rw [map_sub, map_mul, h3, sub_self])
  refine ⟨(∏ i, t i) * s, by rw [map_mul, map_prod]; exact (IsUnit.prod_univ_iff.2 ht).mul h1, ?_⟩
  convert (trivialRelations f C).smul_mem (∏ i, t i) h2 using 1
  ext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← Finset.mul_prod_erase _ t (Finset.mem_univ i)]
  linear_combination (∏ j ∈ Finset.univ.erase i, t j) * h0 i

theorem isLocalizationLike_of_isLocalization (M : Submonoid C) [Algebra C D] [IsScalarTower A C D] [IsLocalization M D] :
    IsLocalizationLike (IsScalarTower.toAlgHom A C D) :=
  ⟨fun d => by
    obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj M d
    exact ⟨c, s, IsLocalization.map_units D s, e⟩, fun c hc => by
    obtain ⟨s, e⟩ := (IsLocalization.map_eq_zero_iff M D c).1 hc
    exact ⟨s, IsLocalization.map_units D s, e⟩⟩

end

open MvPolynomial in
theorem exists_ne_zero_pow_smul_mem_trivialRelations {A C : Type u} [CommRing A] [IsDomain A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] :
    ∃ a : A, a ≠ 0 ∧ ∀ (l : ℕ) (f : Fin l → A) (x : Fin l → C), ∑ i, f i • x i = 0 →
      ∃ n : ℕ, algebraMap A C a ^ n • x ∈ trivialRelations f C := by
  classical
  obtain ⟨N, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹_›
  let m : MonomialOrder (Fin N) := MonomialOrder.lex
  let S : Set (Fin N →₀ ℕ) := {α | ∃ g, π g = 0 ∧ g ≠ 0 ∧ m.degree g = α}
  have hfin : {α | Minimal (· ∈ S) α}.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  have := hfin.fintype
  choose b hb1 hb2 hb3 using fun α : {α | Minimal (· ∈ S) α} => α.2.prop
  let a : A := ∏ α, m.leadingCoeff (b α)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ => m.leadingCoeff_ne_zero_iff.2 (hb2 α)
  have red : ∀ (σ : m.syn) (g : MvPolynomial (Fin N) A), m.toSyn (m.degree g) = σ →
      ∃ (n : ℕ) (r : MvPolynomial (Fin N) A),
        π (MvPolynomial.C a ^ n * g) = π r ∧ ∀ c ∈ r.support, c ∉ S := by
    intro σ
    induction σ using WellFoundedLT.induction with
    | _ σ ih =>
      intro g hg
      subst hg
      set d := m.degree g with hd
      have ih' : ∀ g' : MvPolynomial (Fin N) A, (∀ c ∈ g'.support, m.toSyn c < m.toSyn d) →
          ∃ (n : ℕ) (r : MvPolynomial (Fin N) A),
            π (MvPolynomial.C a ^ n * g') = π r ∧ ∀ c ∈ r.support, c ∉ S := fun g' h => by
        by_cases h0 : g' = 0
        · exact ⟨0, 0, by simp [h0], by simp⟩
        · exact ih _ (h _ ((m.degree_mem_support_iff g').2 h0)) g' rfl
      have lt : ∀ g' : MvPolynomial (Fin N) A, (∀ c ∈ g'.support, m.toSyn c ≤ m.toSyn d) →
          coeff d g' = 0 → ∀ c ∈ g'.support, m.toSyn c < m.toSyn d := fun g' h1 h2 c hc =>
        lt_of_le_of_ne (h1 c hc) fun e =>
          mem_support_iff.1 hc (by rw [m.toSyn.injective e]; exact h2)
      have sub : ∀ g₁ g₂ : MvPolynomial (Fin N) A, m.toSyn (m.degree g₁) ≤ m.toSyn d →
          m.toSyn (m.degree g₂) ≤ m.toSyn d →
          ∀ c ∈ (g₁ - g₂).support, m.toSyn c ≤ m.toSyn d := fun g₁ g₂ h1 h2 c hc => by
        rcases Finset.mem_union.1 (support_sub _ g₁ g₂ hc) with h | h
        exacts [(m.le_degree h).trans h1, (m.le_degree h).trans h2]
      by_cases hS : d ∈ S
      · obtain ⟨β, hβ, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) d hS
        obtain ⟨w, hw⟩ : m.leadingCoeff (b ⟨β, hm⟩) ∣ a :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
        have e : d - β + β = d := tsub_add_cancel_of_le hβ
        obtain ⟨n, r, h1, h2⟩ :=
          ih' (MvPolynomial.C a * g - monomial (d - β) (coeff d g * w) * b ⟨β, hm⟩) (lt _ (sub _ _
          (by
            refine m.degree_mul_le.trans ?_
            rw [m.degree_C, zero_add])
          (by
            refine m.degree_mul_le.trans ?_
            rw [hb3, map_add m.toSyn, ← e, map_add m.toSyn, e]
            exact add_le_add (m.degree_monomial_le _) le_rfl)) (by
          have : coeff β (b ⟨β, hm⟩) = m.leadingCoeff (b ⟨β, hm⟩) := by
            rw [MonomialOrder.leadingCoeff, hb3]
          rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul]
          have hmul := coeff_monomial_mul β (d - β) (g.coeff d * w) (b ⟨β, hm⟩)
          rw [e] at hmul
          rw [hmul, this, hw]
          ring))
        refine ⟨n + 1, r, ?_, h2⟩
        rw [← h1]
        simp only [map_mul, map_sub, hb1, pow_succ]
        ring
      · obtain ⟨n, r, h1, h2⟩ := ih' (g - monomial d (coeff d g))
          (lt _ (sub _ _ le_rfl (m.degree_monomial_le _)) (by simp))
        refine ⟨n, r + monomial d (a ^ n * coeff d g), ?_, fun c hc => ?_⟩
        · rw [map_add, ← h1, ← map_add, ← C_mul_monomial, MvPolynomial.C_pow]
          congr 1
          ring
        · rcases Finset.mem_union.1 (support_add hc) with h | h
          · exact h2 c h
          · rw [Finset.mem_singleton.1 (support_monomial_subset h)]
            exact hS
  refine ⟨a, ha, fun l f x hx => ?_⟩
  choose g hg using fun i => hπ (x i)
  choose n r h1 h2 using fun i => red _ (g i) rfl
  let n₀ := ∑ i, n i
  let r' : Fin l → MvPolynomial (Fin N) A := fun i => a ^ (n₀ - n i) • r i
  have e : ∀ i, π (r' i) = algebraMap A C a ^ n₀ * x i := fun i => by
    have : n i ≤ n₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [map_smul, ← h1, map_mul, map_pow, hg, ← algebraMap_eq, AlgHom.commutes,
      Algebra.smul_def, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel this]
  have h0 : ∑ i, f i • r' i = 0 := by
    by_contra hne
    have hd := (m.degree_mem_support_iff _).2 hne
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hd)
    refine h2 i _ (support_smul (support_smul hi)) ⟨_, ?_, hne, rfl⟩
    simp only [map_sum, map_smul, e, ← mul_smul_comm, ← Finset.mul_sum, hx, mul_zero]
  refine ⟨n₀, ?_⟩
  convert map_mem_trivialRelations π (mem_trivialRelations_of_flat h0) using 1
  ext i
  rw [e]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatLocusOpen
