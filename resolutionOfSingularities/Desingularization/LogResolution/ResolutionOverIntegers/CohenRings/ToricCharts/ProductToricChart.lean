import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogRegularityBoundaryExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BoundaryExtension

universe u

section
variable {r j : ℕ}

def firstCoords (r j : ℕ) : (Fin (r + j) → ℤ) →+ (Fin r → ℤ) where
  toFun v i := v (Fin.castAdd j i)
  map_zero' := rfl
  map_add' _ _ := rfl

def appendAddHom (r j : ℕ) : (Fin r → ℤ) × (Fin j → ℤ) →+ (Fin (r + j) → ℤ) where
  toFun x := Fin.append x.1 x.2
  map_zero' := by funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_add' x y := by funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

def prodFullLattice (Q : AddSubmonoid (Fin r → ℤ)) (j : ℕ) : AddSubmonoid (Fin (r + j) → ℤ) := Q.comap (firstCoords r j)

theorem firstCoords_append (a : Fin r → ℤ) (z : Fin j → ℤ) : firstCoords r j (Fin.append a z) = a := by
  funext i
  simp [firstCoords]

theorem append_mem_prodFullLattice {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} (ha : a ∈ Q) (z : Fin j → ℤ) :
    Fin.append a z ∈ prodFullLattice Q j := by
  show firstCoords r j (Fin.append a z) ∈ Q
  rw [firstCoords_append]
  exact ha

theorem eq_append_castAdd_natAdd (v : Fin (r + j) → ℤ) :
    v = Fin.append (fun i => v (Fin.castAdd j i)) (fun i => v (Fin.natAdd r i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem prodFullLattice_eq_map (Q : AddSubmonoid (Fin r → ℤ)) : prodFullLattice Q j = (Q.prod ⊤).map (appendAddHom r j) := by
  ext v
  constructor
  · intro hv
    exact ⟨(_, fun i => v (Fin.natAdd r i)), ⟨hv, trivial⟩, (eq_append_castAdd_natAdd v).symm⟩
  · rintro ⟨x, ⟨hx, -⟩, rfl⟩
    exact append_mem_prodFullLattice hx x.2

theorem fg_top (j : ℕ) : (⊤ : AddSubmonoid (Fin j → ℤ)).FG := by
  have h1 : AddGroup.FG (Fin j → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have h2 : AddMonoid.FG (Fin j → ℤ) := AddGroup.fg_iff_addMonoid_fg.1 h1
  exact h2.fg_top

theorem isToric_prodFullLattice {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) : IsToric (prodFullLattice Q j) := by
  refine ⟨?_, fun a n hn ha => ?_, ?_⟩
  · rw [prodFullLattice_eq_map]
    exact (hQ.1.prod (fg_top j)).map _
  · have h : n • firstCoords r j a ∈ Q := by rw [← map_nsmul]; exact ha
    exact hQ.2.1 _ n hn h
  · rw [eq_top_iff]
    intro v _
    rw [eq_append_castAdd_natAdd v]
    have hv : Fin.append (fun i => v (Fin.castAdd j i)) (fun i => v (Fin.natAdd r i)) =
        appendAddHom r j ((fun i => v (Fin.castAdd j i)), 0) + appendAddHom r j (0, fun i => v (Fin.natAdd r i)) := by
      rw [← map_add]; simp [appendAddHom]
    rw [hv]
    refine add_mem ?_ (AddSubgroup.subset_closure (append_mem_prodFullLattice Q.zero_mem _))
    have hw : (fun i => v (Fin.castAdd j i)) ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
      rw [hQ.2.2]; trivial
    let f : (Fin r → ℤ) →+ (Fin (r + j) → ℤ) := (appendAddHom r j).comp (AddMonoidHom.inl _ _)
    have h3 := AddSubgroup.mem_map_of_mem f hw
    rw [AddMonoidHom.map_closure] at h3
    refine AddSubgroup.closure_mono ?_ h3
    rintro _ ⟨q, hq, rfl⟩
    exact append_mem_prodFullLattice hq 0

theorem isInterior_prodFullLattice_append {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ} (hα : IsInterior Q α) :
    IsInterior (prodFullLattice Q j) (Fin.append α 0) := by
  refine ⟨append_mem_prodFullLattice hα.1 0, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := hα.2 _ ha
  refine ⟨n, ?_⟩
  show firstCoords r j (n • Fin.append α 0 - a) ∈ Q
  rw [map_sub, map_nsmul, firstCoords_append]
  exact hn
end

section
variable {K K' : Type u} [Field K] [Field K'] {r j : ℕ}

theorem unitMonomial_append (f : K →* K') (e : Fin r → Kˣ) (t : Fin j → K'ˣ) (a : Fin r → ℤ) (z : Fin j → ℤ) :
    unitMonomial (Fin.append (fun i => Units.map f (e i)) t) (Fin.append a z) = f (unitMonomial e a) * unitMonomial t z := by
  have h : ∏ i : Fin r, (Units.map f (e i)) ^ (a i) = Units.map f (∏ i, e i ^ a i) := by
    rw [map_prod]; simp [map_zpow]
  simp only [unitMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right, h, Units.val_mul, Units.coe_map]

theorem unitMonomial_zero (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_single (t : Fin j → K'ˣ) (i : Fin j) (n : ℤ) : unitMonomial t (Pi.single i n) = (t i : K') ^ n := by
  unfold unitMonomial
  rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero]) (by simp)]
  simp
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {r j : ℕ}

theorem zpow_mem_of_mem_of_inv_mem {B : Subalgebra k K'} {u : K'} (h1 : u ∈ B) (h2 : u⁻¹ ∈ B) (n : ℤ) : u ^ n ∈ B := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem h2 m

theorem unitMonomial_mem {B : Subalgebra k K'} (t : Fin j → K'ˣ) (h1 : ∀ i, (t i : K') ∈ B) (h2 : ∀ i, (t i : K')⁻¹ ∈ B)
    (z : Fin j → ℤ) : unitMonomial t z ∈ B := by
  unfold unitMonomial
  rw [Units.coe_prod]
  exact prod_mem fun i _ => by rw [Units.val_zpow_eq_zpow_val]; exact zpow_mem_of_mem_of_inv_mem (h1 i) (h2 i) _

def adjoinProdChart (B : Subalgebra k K) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (t : Fin j → K'ˣ) : Subalgebra k K' :=
  Algebra.adjoin k ((mapToExtensionField (K' := K') B : Set K') ∪
    {f | ∃ q ∈ prodFullLattice Q j, f = unitMonomial (Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) t) q})

theorem adjoinProdChart_le {B : Subalgebra k K} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {t : Fin j → K'ˣ}
    (hB : ∀ q ∈ Q, unitMonomial e q ∈ B) {R' : Subalgebra k K'} (h1 : ∀ b ∈ B, algebraMap K K' b ∈ R')
    (ht1 : ∀ i, (t i : K') ∈ R') (ht2 : ∀ i, (t i : K')⁻¹ ∈ R') : adjoinProdChart B Q e t ≤ R' := by
  apply Algebra.adjoin_le
  rintro _ (hx | ⟨q, hq, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hx
    exact h1 b hb
  · rw [eq_append_castAdd_natAdd q, unitMonomial_append]
    exact mul_mem (h1 _ (hB _ hq)) (unitMonomial_mem t ht1 ht2 _)

theorem laurentExtension_le_adjoinProdChart {B : Subalgebra k K} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {t : Fin j → K'ˣ}
    {φ : K →ₐ[k] K'} (hφ : ∀ x, φ x = algebraMap K K' x) : laurentExtension φ (fun i => (t i : K')) B ≤ adjoinProdChart B Q e t := by
  have hθ : ∀ (i : Fin j) (n : ℤ), (t i : K') ^ n ∈ adjoinProdChart B Q e t := by
    intro i n
    refine Algebra.subset_adjoin (Or.inr ⟨Fin.append 0 (Pi.single i n), append_mem_prodFullLattice Q.zero_mem _, ?_⟩)
    rw [unitMonomial_append, unitMonomial_zero, map_one, one_mul, unitMonomial_single]
  apply Algebra.adjoin_le
  rintro _ ((⟨b, hb, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rw [hφ]; exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))
  · simpa using hθ i 1
  · simpa using hθ i (-1)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K]
  [FaithfulSMul k K']

theorem isUnitIn_comap (φ : K →ₐ[k] K') {R'' : Subalgebra k K'} {x : K} (h : IsUnitIn R'' (φ x)) : IsUnitIn (R''.comap φ) x := by
  refine ⟨(Subalgebra.mem_comap _ _ _).2 h.1, fun hx => h.2.1 (by rw [hx, map_zero]), (Subalgebra.mem_comap _ _ _).2 ?_⟩
  rw [map_inv₀]
  exact h.2.2

theorem isLocalSubalgebra_comap (φ : K →ₐ[k] K') {R'' : Subalgebra k K'} (hL : IsLocalSubalgebra R'') : IsLocalSubalgebra (R''.comap φ) := by
  intro x hx
  rcases hL _ ((Subalgebra.mem_comap _ _ _).1 hx) with h | h
  · exact Or.inl (isUnitIn_comap φ h)
  · refine Or.inr (isUnitIn_comap φ ?_)
    rwa [map_sub, map_one]

theorem radicalIn_spanIn_image_eq_of_isLocalSubalgebra (hB : ChartAxioms k) (φ : K →ₐ[k] K') {B : Subalgebra k K} {S : Set K} {g : K} (hS : S ⊆ B) (hg : g ∈ B)
    (hrad : ∀ R ∈ spec B, radicalIn R (spanIn R S) = radicalIn R {g}) {R'' : Subalgebra k K'} (hL : IsLocalSubalgebra R'')
    (hBR : ∀ b ∈ B, φ b ∈ R'') : radicalIn R'' (spanIn R'' (φ '' S)) = radicalIn R'' {φ g} := by
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre (isLocalSubalgebra_comap φ hL)
    (show B ≤ R''.comap φ from fun b hb => (Subalgebra.mem_comap _ _ _).2 (hBR b hb))
  have h0 : ∀ x ∈ R₀, φ x ∈ R'' := fun x hx => (Subalgebra.mem_comap _ _ _).1 (hdom.1 hx)
  have hBR₀ : B ≤ R₀ := (hB.spec_iff.1 hR₀).2.1
  have hr := hrad R₀ hR₀
  rw [radicalIn_spanIn] at hr
  rw [radicalIn_spanIn]
  apply Set.Subset.antisymm
  · have hsub : φ '' S ⊆ radicalIn R'' {φ g} := by
      rintro _ ⟨s, hs, rfl⟩
      have hs' : s ∈ radicalIn R₀ {g} := by rw [← hr]; exact subset_radicalIn (fun x hx => hBR₀ (hS hx)) hs
      obtain ⟨hsR, n, hn⟩ := hs'
      refine ⟨h0 s hsR, n, ?_⟩
      have h := map_mem_spanIn_image h0 hn
      rwa [map_pow, Set.image_singleton] at h
    calc radicalIn R'' (φ '' S) ⊆ radicalIn R'' (radicalIn R'' {φ g}) := radicalIn_mono hsub
      _ = _ := radicalIn_idem _ _
  · have hsub : {φ g} ⊆ radicalIn R'' (φ '' S) := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hg' : g ∈ radicalIn R₀ S := by
        rw [hr]; exact subset_radicalIn (Set.singleton_subset_iff.2 (hBR₀ hg)) (Set.mem_singleton g)
      obtain ⟨hgR, n, hn⟩ := hg'
      refine ⟨h0 g hgR, n, ?_⟩
      have h := map_mem_spanIn_image h0 hn
      rwa [map_pow] at h
    calc radicalIn R'' {φ g} ⊆ radicalIn R'' (radicalIn R'' (φ '' S)) := radicalIn_mono hsub
      _ = _ := radicalIn_idem _ _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
