import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentOrder
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma monomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : monomial e (a + b) = monomial e a * monomial e b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

lemma monomial_zero {r : ℕ} (e : Fin r → Kˣ) : monomial e 0 = 1 := by simp [monomial]

lemma monomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : monomial e a ≠ 0 := Units.ne_zero _

lemma mem_span_of_coe_mem_spanIn {A : Subalgebra k K} {S : Set A} {z : A}
    (h : (z : K) ∈ spanIn A ((↑) '' S)) : z ∈ Ideal.span S := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h' : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) := by rw [← e1]; exact h
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp h'
  have : w = z := Subtype.val_injective (by simpa using hwz)
  rw [← this]; exact hw

theorem exists_isUnitIn_div_monomial {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {m : K} (hm : m ∈ boundaryMonoid π R) :
    ∃ a ∈ C.Q, IsUnitIn R (m / monomial C.e a) := by
  obtain ⟨a, haQ, u, hu, rfl⟩ := C.mono m hm.1 hm.2.1 hm.2.2
  refine ⟨a, haQ, ?_⟩
  have h0 : monomial C.e a ≠ 0 := monomial_ne_zero _ _
  have : u * ((∏ i, C.e i ^ a i : Kˣ) : K) / monomial C.e a = u := by
    show u * monomial C.e a / monomial C.e a = u
    field_simp
  rw [this]; exact hu

theorem monomial_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπR : π R ⊆ R) (C : LogCoordinates R (π R)) {a : Fin C.r → ℤ}
    (ha : a ∈ C.Q) : monomial C.e a ∈ boundaryMonoid π R ∧ (monomial C.e a ∈ nonUnitsIn R ↔ a ≠ 0) := by
  obtain ⟨a₀, ha₀, hdom, hrad⟩ := C.bdry
  have hmem : monomial C.e a ∈ R := C.mem a ha
  refine ⟨⟨hmem, monomial_ne_zero _ _, fun f hf => ?_⟩, ⟨fun h h0 => ?_, fun h0 => ⟨hmem, fun hu => h0 ?_⟩⟩⟩
  · have hf' : f ∈ radicalIn R (π R) := subset_radicalIn hπR hf
    rw [hrad] at hf'
    obtain ⟨hfR, n, hn⟩ := hf'
    obtain ⟨N, hN⟩ := hdom a ha
    refine ⟨hfR, n * N, ?_⟩
    obtain ⟨c, hc, hfc⟩ := mem_spanIn_singleton.1 hn
    rw [mem_spanIn_singleton]
    refine ⟨c ^ N * monomial C.e (N • a₀ - a), mul_mem (pow_mem hc N) (C.mem _ hN), ?_⟩
    have e1 : monomial C.e (N • a₀ - a) * monomial C.e a = monomial C.e a₀ ^ N := by
      rw [← monomial_add, sub_add_cancel]
      simp [monomial, zpow_mul, Finset.prod_pow, mul_comm]
    rw [pow_mul, hfc, mul_pow, mul_assoc, e1]; rfl
  · subst h0; apply h.2; rw [monomial_zero]; exact isUnitIn_one R
  · have := C.inj a ha 0 C.Q.zero_mem (monomial C.e a) hu (by rw [show ((∏ i, C.e i ^ (0 : Fin C.r → ℤ) i : Kˣ) : K) = 1 by simp, mul_one]; rfl)
    exact this

theorem numParameters_eq_zero (hB : ChartAxioms k) {π : IdealSheaf k K} {R : Subalgebra k K} (hp : IsChartPoint R) (C : LogCoordinates R (π R))
    (hst : nonUnitsIn R ⊆ radicalIn R (nonUnitsIn R ∩ boundaryMonoid π R)) : C.c = 0 := by
  classical
  haveI hloc : IsLocalRing R := hB.loc_iff.1 (hB.pt hp).1
  set I := nonUnitMonomialIdeal R C.e C.Q with hI
  have key : ∀ x : R, ¬ IsUnit x → ∃ n : ℕ, x ^ n ∈ I := by
    intro x hx
    have hxN : (x : K) ∈ nonUnitsIn R := ⟨x.2, fun h => hx ((isUnitIn_coe_iff R x).1 h)⟩
    obtain ⟨-, n, hn⟩ := hst hxN
    refine ⟨n, ?_⟩
    have hsub : nonUnitsIn R ∩ boundaryMonoid π R ⊆ (↑) '' (I : Set R) := by
      rintro m ⟨hmN, hmM⟩
      obtain ⟨a, haQ, u, hu, rfl⟩ := C.mono m hmM.1 hmM.2.1 hmM.2.2
      have ha0 : a ≠ 0 := by
        rintro rfl; apply hmN.2
        have : ((∏ i, C.e i ^ (0 : Fin C.r → ℤ) i : Kˣ) : K) = 1 := by simp
        rw [this, mul_one]; exact hu
      refine ⟨⟨u, hu.1⟩ * ⟨_, C.mem a haQ⟩, ?_, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, haQ, ha0, rfl⟩)
    have h2 : ((x ^ n : R) : K) ∈ spanIn R ((↑) '' (I : Set R)) := by
      rw [Subalgebra.coe_pow]; exact Submodule.span_mono hsub hn
    have h3 := mem_span_of_coe_mem_spanIn h2
    rwa [Ideal.span_eq] at h3
  have hmax : ∀ P : Ideal R, P.IsPrime → I ≤ P → P = IsLocalRing.maximalIdeal R := by
    intro P hP hIP
    apply le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top)
    intro x hx
    obtain ⟨n, hn⟩ := key x ((IsLocalRing.mem_maximalIdeal x).1 hx)
    exact hP.mem_of_pow_mem n (hIP hn)
  have hdim : Ring.KrullDimLE 0 (R ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro J hJ
    have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
    have hle : I ≤ J.comap (Ideal.Quotient.mk I) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact J.zero_mem
    have hP := hmax _ (Ideal.comap_isPrime _ _) hle
    have e := Ideal.map_comap_of_surjective _ hsurj J
    rw [hP] at e
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj (IsLocalRing.maximalIdeal.isMaximal R) with h | h
    · exact absurd (e.symm.trans h) hJ.ne_top
    · rwa [e] at h
  have h1 : ringKrullDim (R ⧸ I) ≤ ((0 : ℕ) : WithBot ℕ∞) := Ring.krullDimLE_iff.1 hdim
  rw [C.dimq] at h1
  have h2 : C.c ≤ 0 := by exact_mod_cast h1
  omega

theorem eq_zero_of_isUnitIn_monomial {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (d : Fin C.r → ℤ)
    (hd : IsUnitIn R (monomial C.e d)) : d = 0 := by
  have hmem : d ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
  have key : ∀ x ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)), ∃ b ∈ C.Q, ∃ c ∈ C.Q, x = b - c := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨x, hx, 0, C.Q.zero_mem, by simp⟩
    | zero => exact ⟨0, C.Q.zero_mem, 0, C.Q.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, c, hc, rfl⟩ := hx
      obtain ⟨b', hb', c', hc', rfl⟩ := hy
      exact ⟨b + b', C.Q.add_mem hb hb', c + c', C.Q.add_mem hc hc', by abel⟩
    | neg x _ hx =>
      obtain ⟨b, hb, c, hc, rfl⟩ := hx
      exact ⟨c, hc, b, hb, by abel⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := key d hmem
  have e1 : ((∏ i, C.e i ^ b i : Kˣ) : K) = monomial C.e (b - c) * ((∏ i, C.e i ^ c i : Kˣ) : K) := by
    show monomial C.e b = monomial C.e (b - c) * monomial C.e c
    rw [← monomial_add, sub_add_cancel]
  rw [C.inj b hb c hc _ hd e1, sub_self]

theorem natCast_mem_pullback {X V : PointSpace k K} {π₀ : IdealSheaf k K} (h : IsGoodLogSetting X π₀ V) {p : ℕ}
    (hp : ∀ R ∈ X, (p : K) ∈ π₀ R) {R : Subalgebra k K} (hR : R ∈ V) : (p : K) ∈ pullback X π₀ R := by
  obtain ⟨R₀, hR₀, hdom⟩ := h.2.2.2.1 R hR
  exact Submodule.subset_span ⟨R₀, hR₀, hdom, hp R₀ hR₀⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
