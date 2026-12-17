import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem radicalIn_subset_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : radicalIn R S ⊆ radicalIn ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton.1 ha
  refine mem_spanIn_singleton.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem mem_radicalIn_mul {R : Subalgebra k K} {m₁ m₂ f : K} (h₁ : f ∈ radicalIn R {m₁}) (h₂ : f ∈ radicalIn R {m₂}) :
    f ∈ radicalIn R {m₁ * m₂} := by
  obtain ⟨hf, a, ha⟩ := h₁
  obtain ⟨-, b, hb⟩ := h₂
  obtain ⟨r, hr⟩ := mem_spanIn_singleton.1 ha
  obtain ⟨s, hs⟩ := mem_spanIn_singleton.1 hb
  exact ⟨hf, a + b, mem_spanIn_singleton.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem mem_radicalIn_pow {R : Subalgebra k K} {m f : K} (h : f ∈ radicalIn R {m}) (e : ℕ) : f ∈ radicalIn R {m ^ e} := by
  induction e with
  | zero => exact ⟨h.1, 0, mem_spanIn_singleton.2 ⟨1, by simp⟩⟩
  | succ e ih =>
    rw [pow_succ]
    exact mem_radicalIn_mul ih h

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem mem_comapBase {R' : Subalgebra k K'} {x : K} : x ∈ comapBase (K' := K') R' ↔ algebraMap K K' x ∈ R' := by
  change (IsScalarTower.toAlgHom k K K') x ∈ R' ↔ _
  rw [IsScalarTower.coe_toAlgHom']

theorem mem_and_exists_liesOver_of_mem_cube {X : PointSpace k K} {π : IdealSheaf k K} {c₀ : ℕ} {μ : K'} {R' : Subalgebra k K'}
    (h : R' ∈ cube X π c₀ μ) : μ ∈ R' ∧ ∃ R₀ ∈ X, ∀ x ∈ R₀, algebraMap K K' x ∈ R' := by
  obtain ⟨⟨R₁, hR₁, j, -, -, A', -, -, hdom⟩, -⟩ := h
  obtain ⟨A, -, hAX, P, hP, rfl⟩ := hR₁
  have hAin : ∀ a ∈ A, algebraMap K K' a ∈ adjoinElement A μ := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, by rw [IsScalarTower.coe_toAlgHom']⟩))
  let φ : A →ₐ[k] adjoinElement A μ :=
    ((IsScalarTower.toAlgHom k K K').comp A.val).codRestrict (adjoinElement A μ) (fun a => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, IsScalarTower.coe_toAlgHom']
      exact hAin _ a.2)
  have hq : (P.comap φ.toRingHom).IsPrime := Ideal.IsPrime.comap _
  refine ⟨hdom.1 (le_localizationAt _ _ (Algebra.subset_adjoin (Or.inr rfl))), localizationAt A (P.comap φ.toRingHom),
    hAX ⟨_, hq, rfl⟩, fun x hx => hdom.1 ?_⟩
  have hle : localizationAt A (P.comap φ.toRingHom) ≤ comapBase (K' := K') (localizationAt (adjoinElement A μ) P) := by
    refine Algebra.adjoin_le (Set.union_subset (fun a ha => ?_) ?_)
    · exact mem_comapBase.2 (le_localizationAt _ _ (hAin a ha))
    · rintro x ⟨b, hb, rfl⟩
      refine mem_comapBase.2 ?_
      rw [map_inv₀]
      exact Algebra.subset_adjoin (Or.inr ⟨φ b, hb, by
        simp [φ, IsScalarTower.coe_toAlgHom']⟩)
  exact mem_comapBase.1 (hle hx)

theorem subset_idealPow_one (π : IdealSheaf k K) (R : Subalgebra k K) : π R ⊆ idealPow π 1 R := fun x hx => by
  show x ∈ ((Submodule.span R (π R)) ^ 1 : Submodule R K)
  rw [pow_one]
  exact Submodule.subset_span hx

theorem pullToExtension_mono {X : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R, J R ⊆ J' R) (R' : Subalgebra k K') :
    pullToExtension X J R' ⊆ pullToExtension X J' R' := by
  unfold pullToExtension spanIn
  exact Submodule.span_mono (Set.image_mono fun f ⟨R, hR, hd, hf⟩ => ⟨R, hR, hd, h R hf⟩)

theorem mem_boundaryMonoid_pullToExtension_of_mem_cube {X : PointSpace k K} {π : IdealSheaf k K} {μ : K'} (hμ : μ ≠ 0) {R' : Subalgebra k K'}
    (h : R' ∈ cube X π 1 μ) : μ ∈ boundaryMonoid (pullToExtension X π) R' := by
  have hμR := (mem_and_exists_liesOver_of_mem_cube h).1
  refine ⟨hμR, hμ, fun f hf => ?_⟩
  have h1 : f ∈ spanIn R' {μ} := h.2 (pullToExtension_mono (subset_idealPow_one π) R' hf)
  obtain ⟨r, hr⟩ := mem_spanIn_singleton.1 h1
  exact ⟨by rw [← hr]; exact R'.mul_mem r.2 hμR, 1, by rw [pow_one]; exact h1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
