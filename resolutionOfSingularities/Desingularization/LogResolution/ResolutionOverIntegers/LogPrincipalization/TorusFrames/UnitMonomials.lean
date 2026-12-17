import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogLatticeLaurentMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  have h := unitMonomial_sub e (a + b) b
  rw [add_sub_cancel_right] at h
  have : unitMonomial e b ≠ 0 := Units.ne_zero _
  rw [h]; field_simp

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)

theorem unitMonomial_mem_of_nonneg (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) {a : Fin C.r → ℤ} (ha : ∀ i, 0 ≤ a i) : unitMonomial C.e a ∈ R :=
  C.mem a ((hQ a).2 ha)

theorem exists_one_le_radicalIn_eq_unitMonomial (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ a₀ : Fin C.r → ℤ, (∀ i, 1 ≤ a₀ i) ∧ radicalIn R πR = radicalIn R {unitMonomial C.e a₀} := by
  obtain ⟨a₀, ha₀, hall, hrad⟩ := C.bdry
  refine ⟨a₀, fun i => ?_, hrad⟩
  have hs : (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := (hQ _).2 (fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h])
  obtain ⟨m, hm⟩ := hall _ hs
  have h1 := ((hQ _).1 hm) i
  have h2 := ((hQ _).1 ha₀) i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h1
  by_contra hc
  have : a₀ i = 0 := by omega
  rw [this, smul_zero] at h1; omega

theorem exists_pow_eq_mul_unitMonomial (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) {a₀ : Fin C.r → ℤ}
    (hrad : radicalIn R πR = radicalIn R {unitMonomial C.e a₀}) {f : K} (hf : f ∈ πR) :
    ∃ (m : ℕ) (c : K), c ∈ R ∧ f ^ m = c * unitMonomial C.e a₀ := by
  have : f ∈ radicalIn R πR := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at this
  obtain ⟨-, m, hm⟩ := this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  exact ⟨m, c, c.2, hc.symm⟩

theorem pow_mem_spanIn_unitMonomial_of_mem (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) (γ : Fin C.r → ℤ)
    (hγ : unitMonomial C.e γ ∈ R) : ∀ f ∈ πR, ∃ m : ℕ, f ^ m ∈ spanIn R {unitMonomial C.e γ} := by
  obtain ⟨a₀, ha₀, hrad⟩ := exists_one_le_radicalIn_eq_unitMonomial C hQ
  intro f hf
  obtain ⟨m, c, hc, hfm⟩ := exists_pow_eq_mul_unitMonomial C hQ hπR hrad hf
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, γ i ≤ (N : ℤ) := ⟨(∑ i, (γ i).toNat), fun i => by
    have h1 : (γ i).toNat ≤ ∑ j, (γ j).toNat :=
      Finset.single_le_sum (f := fun j => (γ j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : γ i ≤ ((γ i).toNat : ℤ) := Int.self_le_toNat _
    omega⟩
  have hge : ∀ i, 0 ≤ (N • a₀ - γ) i := fun i => by
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    have := ha₀ i; have := hN i; nlinarith
  refine ⟨m * N, ?_⟩
  have heq : f ^ (m * N) = (c ^ N * unitMonomial C.e (N • a₀ - γ)) * unitMonomial C.e γ := by
    rw [pow_mul, hfm, mul_pow, unitMonomial_sub, unitMonomial_nsmul]
    have : unitMonomial C.e γ ≠ 0 := Units.ne_zero _
    field_simp
  rw [heq]
  exact Submodule.smul_mem _ (⟨_, R.mul_mem (R.pow_mem hc N) (unitMonomial_mem_of_nonneg C hQ hge)⟩ : R)
    (Submodule.subset_span rfl)

theorem nonneg_of_unitMonomial_mem (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) (γ : Fin C.r → ℤ)
    (hγ : unitMonomial C.e γ ∈ R) : ∀ i, 0 ≤ γ i := by
  have hmono : πR ⊆ radicalIn R {unitMonomial C.e γ} := fun f hf => by
    obtain ⟨m, hm⟩ := pow_mem_spanIn_unitMonomial_of_mem C hQ hπR γ hγ f hf
    exact ⟨hπR hf, m, hm⟩
  obtain ⟨a, ha, u, hu, hua⟩ := C.mono _ hγ (Units.ne_zero _) hmono
  set gp : Fin C.r → ℤ := fun i => max (γ i) 0
  set gm : Fin C.r → ℤ := fun i => max (-γ i) 0
  have hsplit : γ = gp - gm := by ext i; simp only [gp, gm, Pi.sub_apply]; omega
  have hgp : gp ∈ C.Q := (hQ _).2 (fun i => le_max_right _ _)
  have hgm : gm ∈ C.Q := (hQ _).2 (fun i => le_max_right _ _)
  have hsum : a + gm ∈ C.Q := C.Q.add_mem ha hgm
  have heq : unitMonomial C.e gp = u * unitMonomial C.e (a + gm) := by
    have h1 : unitMonomial C.e gp = unitMonomial C.e γ * unitMonomial C.e gm := by
      rw [hsplit, unitMonomial_sub]; have : unitMonomial C.e gm ≠ 0 := Units.ne_zero _; field_simp
    rw [h1, unitMonomial_add, ← mul_assoc, hua]; rfl
  have := C.inj gp hgp (a + gm) hsum u hu heq
  intro i
  have h := congrFun this i
  have hai := ((hQ a).1 ha) i
  rw [hsplit]
  simp only [Pi.add_apply] at h
  simp only [Pi.sub_apply]
  omega

theorem eq_of_mul_unitMonomial_eq (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) {a b : Fin C.r → ℤ} {u u' : K}
    (hu : IsUnitIn R u) (hu' : IsUnitIn R u') (h : u * unitMonomial C.e a = u' * unitMonomial C.e b) : a = b := by
  have h1 : unitMonomial C.e (a - b) = u' / u := by
    rw [unitMonomial_sub]
    have := hu.2.1; have : unitMonomial C.e b ≠ 0 := Units.ne_zero _
    field_simp; linear_combination h
  have h2 : unitMonomial C.e (b - a) = u / u' := by
    rw [unitMonomial_sub]
    have := hu'.2.1; have : unitMonomial C.e a ≠ 0 := Units.ne_zero _
    field_simp; linear_combination -h
  have m1 := nonneg_of_unitMonomial_mem C hQ hπR _ (by rw [h1]; exact (isUnitIn_div hu' hu).1)
  have m2 := nonneg_of_unitMonomial_mem C hQ hπR _ (by rw [h2]; exact (isUnitIn_div hu hu').1)
  ext i; have := m1 i; have := m2 i; simp only [Pi.sub_apply] at *; omega

theorem unitMonomial_single_mem (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) (π : IdealSheaf k K) (hπ : π R = πR) (j : Fin C.r) :
    unitMonomial C.e (Pi.single j 1) ∈ boundaryMonoid π R := by
  have hge : ∀ i, 0 ≤ (Pi.single j 1 : Fin C.r → ℤ) i := fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hm := unitMonomial_mem_of_nonneg C hQ hge
  refine ⟨hm, Units.ne_zero _, fun f hf => ?_⟩
  rw [hπ] at hf
  obtain ⟨m, hm'⟩ := pow_mem_spanIn_unitMonomial_of_mem C hQ hπR _ hm f hf
  exact ⟨hπR hf, m, hm'⟩

theorem one_le_of_eq_mul_unitMonomial (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hπR : πR ⊆ R) {g u : K} {β : Fin C.r → ℤ} (hg : g ∈ πR)
    (hu : IsUnitIn R u) (hgu : g = u * unitMonomial C.e β) : ∀ j, 1 ≤ β j := by
  obtain ⟨a₀, ha₀, hrad⟩ := exists_one_le_radicalIn_eq_unitMonomial C hQ
  obtain ⟨m, c, hc, hgm⟩ := exists_pow_eq_mul_unitMonomial C hQ hπR hrad hg
  have hne : unitMonomial C.e a₀ ≠ 0 := Units.ne_zero _
  have hc' : unitMonomial C.e (m • β - a₀) = c / u ^ m := by
    rw [unitMonomial_sub, unitMonomial_nsmul]
    have := hu.2.1
    have h3 : (u * unitMonomial C.e β) ^ m = c * unitMonomial C.e a₀ := hgu ▸ hgm
    rw [mul_pow] at h3
    field_simp; linear_combination h3
  have hin : c / u ^ m ∈ R := by
    rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hc (R.pow_mem hu.2.2 m)
  have hnn := nonneg_of_unitMonomial_mem C hQ hπR _ (hc' ▸ hin)
  intro j
  have h1 := hnn j; have h2 := ha₀ j
  change 0 ≤ (m • β) j - a₀ j at h1
  rw [Pi.smul_apply, nsmul_eq_mul] at h1
  by_contra hlt
  have : β j ≤ 0 := by omega
  have : (m : ℤ) * β j ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) this
  omega

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
