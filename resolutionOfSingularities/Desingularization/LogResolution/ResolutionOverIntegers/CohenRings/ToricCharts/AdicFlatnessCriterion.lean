import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.RingHom.Flat

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicQuotientLocalization
open Submodule

theorem isPrecomplete_quotient {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    [IsPrecomplete I M] (N : Submodule R M) : IsPrecomplete I (M ⧸ N) := by
  have hmap : ∀ n : ℕ, (I ^ n • ⊤ : Submodule R (M ⧸ N)) = (I ^ n • ⊤ : Submodule R M).map N.mkQ := by
    intro n; rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  refine ⟨fun f hf => ?_⟩
  have hd : ∀ n, ∃ d ∈ (I ^ n • ⊤ : Submodule R M), N.mkQ d = f (n + 1) - f n := by
    intro n
    have h1 : f (n + 1) - f n ∈ (I ^ n • ⊤ : Submodule R (M ⧸ N)) := by
      have := SModEq.sub_mem.1 (hf (Nat.le_succ n))
      simpa using neg_mem this
    rw [hmap] at h1
    obtain ⟨d, hd, e⟩ := Submodule.mem_map.1 h1
    exact ⟨d, hd, e⟩
  choose d hdI hdf using hd
  obtain ⟨l0, hl0⟩ := N.mkQ_surjective (f 0)
  let g : ℕ → M := fun n => l0 + ∑ k ∈ Finset.range n, d k
  have hg : ∀ n, N.mkQ (g n) = f n := by
    intro n
    induction n with
    | zero => simp [g, hl0]
    | succ n ih =>
      have : g (n + 1) = g n + d n := by simp [g, Finset.sum_range_succ, add_assoc]
      rw [this, map_add, ih, hdf]; abel
  have hgc : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    rw [SModEq.sub_mem]
    have : g m - g n = -∑ k ∈ Finset.Ico m n, d k := by
      simp only [g]; rw [← Finset.sum_range_add_sum_Ico d hmn]; abel
    rw [this]
    refine neg_mem (Submodule.sum_mem _ fun k hk => ?_)
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1) (hdI k)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' g hgc
  refine ⟨N.mkQ L, fun n => ?_⟩
  rw [SModEq.sub_mem, ← hg n, ← map_sub, hmap]
  exact Submodule.mem_map_of_mem (SModEq.sub_mem.1 (hL n))

theorem isAdicComplete_quotient_span_sub_mul {S : Type*} [CommRing S] [IsNoetherianRing S] (p c g FF : S) (hFF : FF = p - c * g)
    (hS : IsAdicComplete (Ideal.span {p, c}) S) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {FF}) c}) (S ⧸ Ideal.span {FF}) := by
  subst hFF
  have hpc : Ideal.Quotient.mk (Ideal.span {p - c * g}) p =
      Ideal.Quotient.mk (Ideal.span {p - c * g}) c * Ideal.Quotient.mk (Ideal.span {p - c * g}) g := by
    rw [← map_mul, Ideal.Quotient.eq]; exact Ideal.subset_span rfl
  have hJ : (Ideal.span {p, c}).map (algebraMap S (S ⧸ Ideal.span {p - c * g})) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {p - c * g}) c} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rcases hs with rfl | rfl
      · exact Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ g, by
          rw [Ideal.Quotient.algebraMap_eq, hpc]; exact mul_comm _ _⟩
      · exact Ideal.subset_span rfl
    · exact Ideal.span_mono (by rintro _ rfl; exact ⟨c, by simp, rfl⟩)
  rw [← hJ, IsAdicComplete.map_algebraMap_iff]
  have := hS
  have : IsPrecomplete (Ideal.span {p, c}) (S ⧸ Ideal.span {p - c * g}) :=
    isPrecomplete_quotient (Ideal.span {p, c}) (Ideal.span {p - c * g})
  have : IsHausdorff (Ideal.span {p, c}) (S ⧸ Ideal.span {p - c * g}) :=
    IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson _)
  exact ⟨⟩

theorem flat_of_quotient_pow_equiv_of_isAdicComplete {A B : Type*} [CommRing A] [IsNoetherianRing A] [CommRing B] (ι : A →+* B)
    (x : A) (t : B) (h1 : (Ideal.span {x}).map ι = Ideal.span {t})
    (h2 : ∀ n : ℕ, ∀ b : B, ∃ a : A, b - ι a ∈ Ideal.span {t ^ n})
    (h3 : ∀ n : ℕ, ∀ a : A, ι a ∈ Ideal.span {t ^ n} → a ∈ Ideal.span {x} ^ n)
    (hB : IsAdicComplete (Ideal.span {t}) B) : ι.Flat := by
  letI : Algebra A B := ι.toAlgebra
  show Module.Flat A B
  have hι : ∀ a, algebraMap A B a = ι a := fun _ => rfl
  have : IsAdicComplete (Ideal.span {x}) B := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := B)]
    rwa [RingHom.algebraMap_toAlgebra, h1]
  have hmem : ∀ (n : ℕ) (b : B),
      b ∈ ((Ideal.span {x}) ^ n • ⊤ : Submodule A B) ↔ b ∈ Ideal.span {t ^ n} := by
    intro n b
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow,
      RingHom.algebraMap_toAlgebra, h1, Ideal.span_singleton_pow]
  have hmemA : ∀ (n : ℕ) (a : A),
      a ∈ ((Ideal.span {x}) ^ n • ⊤ : Submodule A A) ↔ a ∈ Ideal.span {x} ^ n := by
    intro n a
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self, Ideal.map_id]
  let f : A →ₗ[A] B := Algebra.linearMap A B
  have hinj : ∀ n : ℕ, Function.Injective (f.reduceModIdeal ((Ideal.span {x}) ^ n)) := by
    intro n u w h
    induction u using Submodule.Quotient.induction_on with | H a =>
    induction w using Submodule.Quotient.induction_on with | H a' =>
    rw [LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq,
      hmem] at h
    rw [Submodule.Quotient.eq, hmemA]
    apply h3
    simpa [f, hι, map_sub] using h
  have hsurj : ∀ n : ℕ, Function.Surjective (f.reduceModIdeal ((Ideal.span {x}) ^ n)) := by
    intro n u
    induction u using Submodule.Quotient.induction_on with | H b =>
    obtain ⟨a, ha⟩ := h2 n b
    refine ⟨Submodule.Quotient.mk a, ?_⟩
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq, hmem]
    have := neg_mem ha
    simpa [f, hι, neg_sub] using this
  let Φ := AdicCompletion.map (Ideal.span {x}) f
  have hbij : Function.Bijective Φ := by
    constructor
    · intro u w h
      ext n
      apply hinj n
      have := congrArg (fun y => y.val n) h
      simpa [Φ, AdicCompletion.map_val_apply] using this
    · intro y
      choose xn hxn using fun n => hsurj n (y.val n)
      refine ⟨⟨xn, fun {m n} hmn => ?_⟩, ?_⟩
      · apply hinj m
        rw [hxn m, ← y.prop hmn, ← hxn n]
        exact (LinearMap.congr_fun
          (AdicCompletion.transitionMap_comp_reduceModIdeal (I := Ideal.span {x}) f hmn) (xn n)).symm
      · ext n
        simp only [Φ, AdicCompletion.map_val_apply]
        exact hxn n
  let e : AdicCompletion (Ideal.span {x}) A ≃ₗ[A] B :=
    (LinearEquiv.ofBijective (Φ.restrictScalars A) hbij).trans
      (AdicCompletion.ofLinearEquiv (Ideal.span {x}) B).symm
  exact Module.Flat.of_linearEquiv e.symm

theorem exists_isPrime_comap_eq_and_mem {A B : Type*} [CommRing A] [CommRing B] (ι : A →+* B) (x : A) (t : B)
    (h2 : ∀ b : B, ∃ a : A, b - ι a ∈ Ideal.span {t})
    (h3 : ∀ a : A, ι a ∈ Ideal.span {t} → a ∈ Ideal.span {x})
    (P : Ideal A) [P.IsPrime] (hxP : x ∈ P) :
    ∃ Z : Ideal B, Z.IsPrime ∧ Z.comap ι = P ∧ t ∈ Z := by
  let ψ : A →+* B ⧸ Ideal.span {t} := (Ideal.Quotient.mk _).comp ι
  have hψ : Function.Surjective ψ := by
    intro u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨a, ha⟩ := h2 b
    exact ⟨a, (Ideal.Quotient.eq.2 ha).symm⟩
  have hker : RingHom.ker ψ ≤ P := by
    intro a ha
    have : ι a ∈ Ideal.span {t} := Ideal.Quotient.eq_zero_iff_mem.1 ha
    exact (Ideal.span_singleton_le_iff_mem P).2 hxP (h3 a this)
  have hpr : (P.map ψ).IsPrime := Ideal.map_isPrime_of_surjective hψ hker
  refine ⟨(P.map ψ).comap (Ideal.Quotient.mk _), Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap]
    change (P.map ψ).comap ψ = P
    rw [Ideal.comap_map_of_surjective _ hψ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hker
  · show Ideal.Quotient.mk _ t ∈ P.map ψ
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t)]
    exact zero_mem _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicQuotientLocalization
