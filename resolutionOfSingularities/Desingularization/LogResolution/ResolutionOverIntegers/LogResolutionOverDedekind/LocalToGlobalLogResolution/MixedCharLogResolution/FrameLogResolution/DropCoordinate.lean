import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}

theorem coe_prod_chartUnits_pow (C : LogCoordinates R πR) (a : Fin C.r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ((∏ i, C.e i ^ a i : Kˣ) : K) = ∏ i, C.boundaryEquation i ^ (a i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  conv_lhs => rw [← Int.toNat_of_nonneg (ha i)]
  rw [zpow_natCast]; rfl

theorem exists_radicalIn_eq_prod_boundaryEquation_pow (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) :
    ∃ b₀ : Fin C.r → ℕ, (∀ i, 1 ≤ b₀ i) ∧ radicalIn R πR = radicalIn R {∏ i, C.boundaryEquation i ^ b₀ i} := by
  obtain ⟨a₀, ha₀, hord, hrad0⟩ := C.bdry
  have hnn := (hS a₀).1 ha₀
  refine ⟨fun i => (a₀ i).toNat, fun i => ?_, by rw [hrad0, coe_prod_chartUnits_pow C a₀ hnn]⟩
  obtain ⟨n, hn⟩ := hord (Pi.single i 1) ((hS _).2 fun l => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  have h1 := (hS _).1 hn i
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
  have h2 := hnn i
  show 1 ≤ (a₀ i).toNat
  by_contra hlt
  have : a₀ i = 0 := by omega
  rw [this, mul_zero] at h1; omega

theorem prod_pow_mem_spanIn_singleton {r : ℕ} {x : Fin r → K} (hxR : ∀ i, x i ∈ R) (b : Fin r → ℕ) {j : Fin r} (hj : 1 ≤ b j) :
    ∏ i, x i ^ b i ∈ spanIn R {x j} := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  refine mem_spanIn_singleton_iff.2 ⟨x j ^ (b j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ b i,
    R.mul_mem (R.pow_mem (hxR j) _) (Subalgebra.prod_mem _ fun i _ => R.pow_mem (hxR i) _), ?_⟩
  have : x j ^ b j = x j ^ (b j - 1) * x j := by rw [← pow_succ]; congr 1; omega
  rw [this]; ring

theorem mul_eq_inv_mul_mul {u A B : K} (hu : u ≠ 0) : A * B = u⁻¹ * B * (u * A) := by
  rw [show u⁻¹ * B * (u * A) = (u⁻¹ * u) * (A * B) by ring, inv_mul_cancel₀ hu, one_mul]

def dropCoordinate {r : ℕ} (x : Fin r → K) (j : Fin r) : Fin r → K := fun i => if i = j then 1 else x i

theorem dropCoordinate_mem {r : ℕ} {x : Fin r → K} (hxR : ∀ i, x i ∈ R) (j i : Fin r) : dropCoordinate x j i ∈ R := by
  unfold dropCoordinate; split_ifs
  · exact R.one_mem
  · exact hxR i

theorem prod_dropCoordinate_pow_mem_spanIn {r : ℕ} {x : Fin r → K} (hxR : ∀ i, x i ∈ R) (j : Fin r) (b : Fin r → ℕ) (hbj : b j = 0)
    {u : K} (hu : IsUnitIn R u) : (∏ i, dropCoordinate x j i) ^ (∑ i, b i) ∈ spanIn R {u * ∏ i, x i ^ b i} := by
  set N := ∑ i, b i
  have hle : ∀ i, b i ≤ N := fun i => Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
  have key : ∀ i, dropCoordinate x j i ^ N = x i ^ b i * dropCoordinate x j i ^ (N - b i) := by
    intro i
    unfold dropCoordinate
    by_cases h : i = j
    · subst h; simp [hbj]
    · simp only [if_neg h]; rw [← pow_add]; congr 1; have := hle i; omega
  rw [← Finset.prod_pow, Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib]
  refine mem_spanIn_singleton_iff.2 ⟨u⁻¹ * ∏ i, dropCoordinate x j i ^ (N - b i), R.mul_mem hu.2.2 (Subalgebra.prod_mem _ fun i _ =>
    R.pow_mem (dropCoordinate_mem hxR j i) _), mul_eq_inv_mul_mul hu.2.1⟩

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_mem_spec {X : PointSpace k K} (hX : IsNormalVariety X) {R0 : Subalgebra k K} (h : R0 ∈ X) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R0 ∈ spec A ∧ spec A ⊆ X := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  rw [hXe] at h ⊢
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 h
  exact ⟨A, hch A hAs, hRA, Set.subset_biUnion_of_mem hAs⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((chartAxioms_of_isNoetherianRing k).spec_iff.1 h).2.1

theorem pullback_subset {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hI : IsCoherentIdeal X π) (R : Subalgebra k K) :
    pullback X π R ⊆ R := by
  unfold pullback
  apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset
  rintro f ⟨R0, hR0, hdom, hf⟩
  obtain ⟨A, hA, hRA, hsub⟩ := exists_isNormalAffineChart_mem_spec hX hR0
  obtain ⟨S, -, hSA, -, hS⟩ := hI A hA hsub
  rw [hS R0 hRA] at hf
  exact hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset (fun z hz => le_of_mem_spec hRA (hSA hz)) hf)

theorem isUnitIn_of_pullback_eq_spanIn {X : PointSpace k K} {π : IdealSheaf k K} (hI : IsCoherentIdeal X π) {chart R0 R O : Subalgebra k K} (hA0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart chart)
    (hsub : spec chart ⊆ X) (hR0 : R0 ∈ spec chart) (hR0X : R0 ∈ X) (hdom : Dominates R R0) (hOA : O ∈ spec chart)
    (hRO : R ≤ O) (h1 : (1 : K) ∈ π O) {g : K} (hgR : g ∈ R) (hg : pullback X π R = spanIn R {g}) : IsUnitIn O g := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨S, -, -, -, hS⟩ := hI chart hA0 hsub
  have hOloc : IsLocalSubalgebra O := (hB.spec_iff.1 hOA).1
  obtain ⟨s, hsS, hsO⟩ : ∃ s ∈ S, s ∉ nonUnitsIn O := by
    by_contra hc; push Not at hc
    have h2 := spanIn_subset_nonUnitsIn (le_refl O) hOloc hc
    rw [← hS O hOA] at h2
    exact (h2 h1).2 ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
  have hsR0 : s ∈ π R0 := by rw [hS R0 hR0]; unfold spanIn; exact Submodule.subset_span hsS
  have hsP : s ∈ pullback X π R := by unfold pullback spanIn; exact Submodule.subset_span ⟨R0, hR0X, hdom, hsR0⟩
  rw [hg] at hsP
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hsP
  have hu : IsUnitIn O (r * g) := by
    by_contra hn; exact hsO ⟨O.mul_mem (hRO hr) (hRO hgR), hn⟩
  exact isUnitIn_of_isUnitIn_mul (hRO hr) (hRO hgR) hu

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop
