import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

section
variable {K : Type u} [Field K]

theorem prod_zpow_eq_prod_pow_toNat {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (h : ∀ i, 0 ≤ a i) :
    ((∏ i, e i ^ a i : Kˣ) : K) = ∏ i, (e i : K) ^ (a i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val]
  calc (e i : K) ^ (a i) = (e i : K) ^ ((a i).toNat : ℤ) := by rw [Int.toNat_of_nonneg (h i)]
    _ = (e i : K) ^ (a i).toNat := zpow_natCast _ _

theorem prod_zpow_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) :
    (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j : Kˣ) = e i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same, zpow_one]

theorem prod_zpow_eq_mul_prod_zpow_sub_single {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (i : Fin r) :
    (∏ j, e j ^ a j : Kˣ) = e i * ∏ j, e j ^ ((a - Pi.single i (1 : ℤ) : Fin r → ℤ) j) := by
  conv_rhs => rw [← prod_zpow_single e i, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← zpow_add, Pi.sub_apply, add_sub_cancel]

end

theorem exists_monomial_generator_of_isStrictNormalCrossingsPrincipal {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [IsNoetherianRing k]
    {π0 : IdealSheaf k K} {R : Subalgebra k K} (_hRpt : IsChartPoint R) (hs : IsStrictNormalCrossingsPrincipal π0 R) (h1 : (1 : K) ∉ π0 R)
    (hsub : π0 R ⊆ R) (p : ℕ) (hp : (p : K) ∈ π0 R) :
    ∃ (m : ℕ) (x : Fin m → R) (α : Fin m → ℕ) (g1 : R), (∃ i, α i ≠ 0) ∧
      (Ideal.span (Set.range x) : Set R) = nonunits R ∧ ringKrullDim R = m ∧
      π0 R = spanIn R {((∏ i, x i ^ α i : R) : K)} ∧ (p : R) = (∏ i, x i ^ α i) * g1 := by
  classical
  obtain ⟨⟨C, hQ⟩, g, hg⟩ := hs
  set mo : (Fin C.r → ℤ) → K := fun a => ((∏ i, C.e i ^ a i : Kˣ) : K) with hmo
  have hmoR : ∀ a, (∀ i, 0 ≤ a i) → mo a ∈ R := fun a ha => C.mem a ((hQ a).2 ha)
  have hsing : ∀ i, (∀ j, 0 ≤ (Pi.single i (1 : ℤ) : Fin C.r → ℤ) j) := fun i j => by
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have heR : ∀ i, (C.e i : K) ∈ R := fun i => by
    have := hmoR _ (hsing i); simp only [hmo, prod_zpow_single] at this; exact this
  let ei : Fin C.r → R := fun i => ⟨C.e i, heR i⟩
  let yy : Fin C.c → R := fun j => ⟨C.y j, C.yR j⟩
  let x : Fin (C.r + C.c) → R := Fin.append ei yy
  have hgR : g ∈ R := hsub (hg ▸ Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a0, ha0Q, -, hrad⟩ := C.bdry
    have hm : mo a0 ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (π0 R) := by
      rw [hrad]
      exact ⟨C.mem a0 ha0Q, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hm
    have h0 : (Submodule.span R (π0 R) : Submodule R K) = ⊥ := by
      rw [hg, Submodule.span_eq_bot]
      intro f hf
      have : f ∈ (Submodule.span R {(0 : K)} : Submodule R K) := hf
      rwa [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    have : mo a0 ^ n ∈ (Submodule.span R (π0 R) : Submodule R K) := hn
    rw [h0, Submodule.mem_bot] at this
    exact (Units.ne_zero _) (pow_eq_zero_iff'.1 this).1
  have hrad : π0 R ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g} := fun f hf => ⟨hsub hf, 1, by rw [pow_one, ← hg]; exact hf⟩
  obtain ⟨a, haQ, u, hu, hgu⟩ := C.mono g hgR hg0 hrad
  have ha : ∀ i, 0 ≤ a i := (hQ a).1 haQ
  let α : Fin (C.r + C.c) → ℕ := Fin.append (fun i => (a i).toNat) (fun _ => 0)
  have hprod : ((∏ i, x i ^ α i : R) : K) = mo a := by
    show ((∏ i, x i ^ α i : R) : K) = ((∏ i, C.e i ^ a i : Kˣ) : K)
    rw [prod_zpow_eq_prod_pow_toNat _ _ ha]
    push_cast
    rw [Fin.prod_univ_add]
    simp [x, α, ei]
  have hπ : π0 R = spanIn R {mo a} := by
    rw [hg, hgu]
    have hU : IsUnit (⟨u, hu.1⟩ : R) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit _).1 hu
    unfold spanIn
    congr 1
    exact Submodule.span_singleton_smul_eq hU (mo a)
  refine ⟨C.r + C.c, x, α, ?_⟩
  have hpm : (p : K) ∈ (Submodule.span R {mo a} : Submodule R K) := by
    have : (p : K) ∈ spanIn R {mo a} := hπ ▸ hp
    exact this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton).1 hpm
  have hmono_mem : ∀ b ∈ C.Q, b ≠ 0 → mo b ∈ (Submodule.span R (Set.range fun i => (x i : K)) : Submodule R K) := by
    intro b hbQ hb0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb0
    have hb : ∀ i, 0 ≤ b i := (hQ b).1 hbQ
    have hbs : ∀ i, 0 ≤ (b - Pi.single j (1 : ℤ) : Fin C.r → ℤ) i := fun i => by
      by_cases h : i = j
      · subst h; simp only [Pi.sub_apply, Pi.single_eq_same]; have := hb i; simp at hj; omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]; exact hb i
    have e1 : mo b = (⟨mo (b - Pi.single j (1 : ℤ)), hmoR _ hbs⟩ : R) • ((x (Fin.castAdd C.c j) : R) : K) := by
      rw [Subalgebra.smul_def]
      simp only [hmo, x, ei, Fin.append_left]
      rw [prod_zpow_eq_mul_prod_zpow_sub_single (C.e) b j, Units.val_mul, mul_comm, smul_eq_mul]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hsp : (Submodule.span R (Set.range fun i => (x i : K)) : Submodule R K) =
      Submodule.span R ({f | ∃ b ∈ C.Q, b ≠ 0 ∧ f = ((∏ i, C.e i ^ b i : Kˣ) : K)} ∪ Set.range C.y) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left j =>
        refine Submodule.subset_span (Or.inl ⟨Pi.single j 1, (hQ _).2 (hsing j), ?_, ?_⟩)
        · intro h; have := congrFun h j; simp at this
        · simp [x, ei, prod_zpow_single]
      | right j => exact Submodule.subset_span (Or.inr ⟨j, by simp [x, yy]⟩)
    · rw [Submodule.span_le]
      rintro f (⟨b, hbQ, hb0, rfl⟩ | ⟨j, rfl⟩)
      · exact hmono_mem b hbQ hb0
      · exact Submodule.subset_span ⟨Fin.natAdd C.r j, by simp [x, yy]⟩
  refine ⟨c, ?_, ?_, C.dim, ?_, ?_⟩
  · by_contra hα
    push Not at hα
    have ha0 : a = 0 := funext fun i => by
      have := hα (Fin.castAdd C.c i)
      simp only [α, Fin.append_left] at this
      have := ha i
      simp only [Pi.zero_apply]; omega
    apply h1
    rw [hπ, ha0]
    have : mo 0 = 1 := by simp [hmo]
    rw [this]
    exact Submodule.subset_span rfl
  · ext r
    rw [SetLike.mem_coe, mem_nonunits_iff]
    have e1 : r ∈ Ideal.span (Set.range x) ↔
        (r : K) ∈ (Submodule.span R (Set.range fun i => (x i : K)) : Submodule R K) := by
      have : (Set.range fun i => (x i : K)) = (Algebra.linearMap R K) '' Set.range x := by
        rw [← Set.range_comp]; rfl
      rw [this, ← Submodule.map_span]
      constructor
      · intro h; exact Submodule.mem_map_of_mem h
      · rintro ⟨y, hy, hyr⟩
        have : y = r := Subtype.ext hyr
        rwa [← this]
    rw [e1, hsp]
    have hmax := C.maxl
    have e2 : (r : K) ∈ (Submodule.span R ({f | ∃ b ∈ C.Q, b ≠ 0 ∧ f = ((∏ i, C.e i ^ b i : Kˣ) : K)} ∪
        Set.range C.y) : Submodule R K) ↔ (r : K) ∈ nonUnitsIn R := by
      rw [hmax]; rfl
    rw [e2]
    constructor
    · rintro ⟨-, h⟩ hu; exact h ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit r).2 hu)
    · intro h; exact ⟨r.2, fun hu => h ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit r).1 hu)⟩
  · rw [hprod]; exact hπ
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, hprod]
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    push_cast
    rw [← hc, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator
