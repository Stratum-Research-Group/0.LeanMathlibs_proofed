import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_eq_mul_of_mem_spanIn {R : Subalgebra k K} {a x : K} (h : x ∈ spanIn R {a}) : ∃ c ∈ R, x = c * a := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, c.2, rfl⟩

theorem mem_spanIn_self (R : Subalgebra k K) (a : K) : a ∈ spanIn R {a} := Submodule.subset_span rfl

theorem ne_zero_of_spanIn_eq {R : Subalgebra k K} {N : Set K} {m m₁ : K} (hm : m ≠ 0) (h : N = spanIn R {m})
    (h₁ : N = spanIn R {m₁}) : m₁ ≠ 0 := by
  rintro rfl
  have hmN : m ∈ N := by rw [h]; exact mem_spanIn_self R m
  rw [h₁] at hmN
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_mem_spanIn hmN
  exact hm (by rw [hc, mul_zero])

theorem div_mem_of_mem_spanIn {R : Subalgebra k K} {a b : K} (hb : b ≠ 0) (h : a ∈ spanIn R {b}) : a / b ∈ R := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_mul_of_mem_spanIn h
  rwa [mul_div_cancel_right₀ _ hb]

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {m : K} (hu : IsUnitIn R m) : (1 : K) ∈ spanIn R {m} := by
  have : (1 : K) = m⁻¹ * m := (inv_mul_cancel₀ hu.2.1).symm
  rw [this]
  exact Submodule.smul_mem _ (⟨m⁻¹, hu.2.2⟩ : R) (mem_spanIn_self R m)

theorem isUnitIn_of_spanIn_eq_of_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {N : Set K} {m m₁ : K} (hm : m ∈ boundaryMonoid π R)
    (h1 : (1 : K) ∈ π R) (h : N = spanIn R {m}) (h₁ : N = spanIn R {m₁}) (hm₁ : m₁ ∈ R) : IsUnitIn R m₁ := by
  have hN : (1 : K) ∈ N := by rw [h]; exact one_mem_spanIn_of_isUnitIn (isUnitIn_of_mem_boundaryMonoid_of_one_mem hm h1)
  rw [h₁] at hN
  exact isUnitIn_of_one_mem_spanIn hm₁ hN

variable [FaithfulSMul k K]

theorem boundaryIdeal_subset (hv : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) : ∀ R ∈ F.X, F.π R ⊆ R := by
  intro R hR
  obtain ⟨A, hA, hRA, hAX⟩ := hv.pt F.var hR
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A hA hAX
  rw [hS R hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem idealNorm_eq_toFun_of_spanIn_eq (hp : ValuativePointProperties k) {W V' : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} {m : K}
    (hW : IsNormalVariety W) (hVW : V' ⊆ W) (hR : R ∈ V') (hc : w.IsCentredAt R) (hm : m ∈ R) (hJ : J R = spanIn R {m}) :
    idealNorm V' J w = w.v m := by
  rw [hp.norm_res hW hVW ⟨R, hR, hc⟩]
  obtain ⟨⟨g, hg, he⟩, -⟩ := hp.norm hW (hVW hR) hc (Set.finite_singleton m) (Set.singleton_nonempty m)
    (Set.singleton_subset_iff.2 hm) hJ
  rw [he, Set.mem_singleton_iff.1 hg]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem one_mem_pullback_comapBase_of_one_mem_pullToExtension [FaithfulSMul k K] (hb : ChartAxioms k) {X : PointSpace k K} {π : IdealSheaf k K}
    (hπ : ∀ R ∈ X, π R ⊆ R) {V' : PointSpace k K} {R' : Subalgebra k K'} (hR' : IsLocalSubalgebra R')
    (h1 : (1 : K') ∈ pullToExtension V' (pullback X π) R') : (1 : K) ∈ pullback X π (comapBase R') := by
  have := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  by_cases hex : ∃ f, (∃ R ∈ V', Dominates (comapBase R') R ∧ f ∈ pullback X π R) ∧ IsUnitIn R' (algebraMap K K' f)
  · obtain ⟨f, ⟨R, _, hd, hf⟩, hu⟩ := hex
    have hf' : f ∈ pullback X π (comapBase R') := pullback_subset_pullback_of_dominates hd hf
    have hu' : IsUnitIn (comapBase R') f := isUnitIn_comapBase_iff.2 hu
    have h1' : (1 : K) = f⁻¹ * f := (inv_mul_cancel₀ hu'.2.1).symm
    rw [h1']
    exact Submodule.smul_mem (Submodule.span (comapBase R') _) (⟨f⁻¹, hu'.2.2⟩ : comapBase R') hf'
  · exfalso
    have hsub : (algebraMap K K') '' {f | ∃ R ∈ V', Dominates (comapBase R') R ∧ f ∈ pullback X π R} ⊆ nonUnitsIn R' := by
      rintro _ ⟨f, ⟨R, hRV, hd, hf⟩, rfl⟩
      exact ⟨hd.1 (pullback_subset_of_forall hπ R hf), fun hu => hex ⟨f, ⟨R, hRV, hd, hf⟩, hu⟩⟩
    have := spanIn_mono le_rfl hsub h1
    rw [hb.nonU_add hR'] at this
    exact this.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩

theorem isCentredAt_restrict_comapBase {w' : LocalSeminorm k K'} {R' : Subalgebra k K'} (hc : w'.IsCentredAt R') :
    (restrict (K := K) w').IsCentredAt (comapBase R') :=
  ⟨comapBase_mono hc.1, fun f hf => ⟨(hc.2 _ hf).1, by rw [isUnitIn_comapBase_iff]; exact (hc.2 _ hf).2⟩⟩

theorem radiusTorsorUnit_eq_mul_algebraMap {m₁ m₂ n₁ n₂ : K} {r : ℕ} {T : K'} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hm₁ : m₁ ≠ 0) :
    radiusTorsorUnit m₁ m₂ r T = radiusTorsorUnit n₁ n₂ r T * algebraMap K K' (m₂ / n₂ * (n₁ / m₁)) := by
  unfold radiusTorsorUnit
  rw [mul_right_comm, ← map_mul]
  congr 2
  field_simp
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
