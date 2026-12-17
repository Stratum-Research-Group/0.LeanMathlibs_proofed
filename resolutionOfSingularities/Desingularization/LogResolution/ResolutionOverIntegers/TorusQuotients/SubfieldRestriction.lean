import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SliceMonomialBounds
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem localSeminorm_zero (w : LocalSeminorm k K) : w.v 0 = 0 := by
  by_contra h
  have h0 : (0 : K) ∈ w.R := w.R.zero_mem
  have := (w.supp 0 h0).not.1 h
  exact this (fun hu => hu.2.1 rfl)

theorem isUnit_div_of_spanIn_pair_eq_singleton (w : LocalSeminorm k K) (R : Subalgebra k K) (hc : w.IsCentredAt R) (x y g : K) (hx : x ∈ R) (hy : y ∈ R)
    (hsp : spanIn R {x, y} = spanIn R {g}) (hv : w.v x = w.v y) (hpos : 0 < w.v x) : IsUnitIn R (y / x) := by
  have hgs : g ∈ spanIn R {x, y} := by
    rw [hsp]; exact Submodule.subset_span (Set.mem_singleton g)
  have hxs : x ∈ spanIn R {g} := by
    rw [← hsp]; exact Submodule.subset_span (by simp)
  have hys : y ∈ spanIn R {g} := by
    rw [← hsp]; exact Submodule.subset_span (by simp)
  obtain ⟨γ, δ, hgd⟩ := Submodule.mem_span_pair.1 hgs
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hxs
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 hys
  simp only [Subalgebra.smul_def, smul_eq_mul] at hgd hα hβ
  have hRw : ∀ z ∈ R, z ∈ w.R := fun z hz => hc.1 hz
  have hle1 : ∀ z ∈ R, w.v z ≤ 1 := fun z hz => (hc.2 z hz).1
  have hgR : g ∈ R := by
    rw [← hgd]; exact R.add_mem (R.mul_mem γ.2 hx) (R.mul_mem δ.2 hy)
  have hx0 : x ≠ 0 := by intro h; rw [h, localSeminorm_zero] at hpos; exact lt_irrefl _ hpos
  have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hα; exact hx0 hα.symm
  have h1 : (γ : K) * α + δ * β = 1 := by
    have : g * ((γ : K) * α + δ * β) = g * 1 := by
      rw [mul_one]; conv_rhs => rw [← hgd]
      rw [← hα, ← hβ]; ring
    exact mul_left_cancel₀ hg0 this
  have hvx : w.v x = w.v α * w.v g := by rw [← hα]; exact w.mul _ (hRw _ α.2) _ (hRw _ hgR)
  have hvy : w.v y = w.v β * w.v g := by rw [← hβ]; exact w.mul _ (hRw _ β.2) _ (hRw _ hgR)
  have hvg : 0 < w.v g := by
    rcases (w.nonneg g).lt_or_eq with h | h
    · exact h
    · rw [hvx, ← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  have hunit : ∀ z ∈ R, w.v z = 1 → IsUnitIn R z := by
    intro z hz h
    by_contra hn
    have := ((hc.2 z hz).2).2 hn
    rw [h] at this; exact lt_irrefl _ this
  have hmax : 1 ≤ max (w.v ((γ : K) * α)) (w.v ((δ : K) * β)) := by
    have := w.add _ (hRw _ (R.mul_mem γ.2 α.2)) _ (hRw _ (R.mul_mem δ.2 β.2))
    rw [h1, w.one] at this; exact this
  have hprod : ∀ c d : R, 1 ≤ w.v ((c : K) * d) → w.v (d : K) = 1 := by
    intro c d h
    rw [w.mul _ (hRw _ c.2) _ (hRw _ d.2)] at h
    have hc1 := hle1 _ c.2; have hd1 := hle1 _ d.2
    have hc0 := w.nonneg (c : K); have hd0 := w.nonneg (d : K)
    apply le_antisymm hd1
    nlinarith
  have hαβ : w.v (α : K) = 1 ∧ w.v (β : K) = 1 := by
    rcases le_max_iff.1 hmax with h | h
    · have ha := hprod γ α h
      refine ⟨ha, ?_⟩
      have : w.v (β : K) * w.v g = 1 * w.v g := by rw [← hvy, ← hv, hvx, ha]
      exact mul_right_cancel₀ hvg.ne' this
    · have hb := hprod δ β h
      refine ⟨?_, hb⟩
      have : w.v (α : K) * w.v g = 1 * w.v g := by rw [← hvx, hv, hvy, hb]
      exact mul_right_cancel₀ hvg.ne' this
  have uα := hunit _ α.2 hαβ.1
  have uβ := hunit _ β.2 hαβ.2
  have hyx : y / x = (β : K) * (α : K)⁻¹ := by
    rw [← hα, ← hβ]; field_simp
  rw [hyx]
  refine ⟨R.mul_mem uβ.1 uα.2.2, mul_ne_zero uβ.2.1 (inv_ne_zero uα.2.1), ?_⟩
  rw [mul_inv, inv_inv]
  exact R.mul_mem uβ.2.2 uα.1
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase {R' : Subalgebra k K'} {f : K} : f ∈ comapBase (K := K) R' ↔ algebraMap K K' f ∈ R' := by
  change (IsScalarTower.toAlgHom k K K') f ∈ R' ↔ _
  rw [IsScalarTower.coe_toAlgHom']

theorem isCenteredAt_comapBase_restrictToSubfield (u : LocalSeminorm k K') (R' : Subalgebra k K') (hc : u.IsCentredAt R') :
    (restrictToSubfield (K := K) u).IsCentredAt (comapBase (K := K) R') := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · exact (mem_comapBase (K := K)).2 (hc.1 ((mem_comapBase (K := K)).1 hf))
  · have hf' := (mem_comapBase (K := K)).1 hf
    have h := hc.2 _ hf'
    refine ⟨h.1, ?_⟩
    have hu : IsUnitIn (comapBase (K := K) R') f ↔ IsUnitIn R' (algebraMap K K' f) := by
      unfold IsUnitIn
      rw [mem_comapBase (K := K), mem_comapBase (K := K), map_inv₀, (algebraMap K K').injective.ne_iff' (map_zero _)]
    rw [hu]; exact h.2
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCenteredAt_of_dominates (w : LocalSeminorm k K) (R R₀ : Subalgebra k K) (hc : w.IsCentredAt R) (hd : Dominates R R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ?_⟩
  have h := hc.2 f (hd.1 hf)
  refine ⟨h.1, ⟨fun hl hu => ?_, fun hn => ?_⟩⟩
  · have hu' : IsUnitIn R f := ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
    exact (h.2.1 hl) hu'
  · exact h.2.2 (hd.2 ⟨hf, hn⟩).2

theorem mem_and_le_idealNorm_of_mem_pullback (W : PointSpace k K) (J : IdealSheaf k K) (hJR : ∀ R₀ ∈ W, J R₀ ⊆ (R₀ : Set K))
    (w : LocalSeminorm k K) (R : Subalgebra k K) (hc : w.IsCentredAt R) (f : K) (hf : f ∈ pullback W J R) :
    f ∈ R ∧ w.v f ≤ idealNorm W J w := by
  have hbdd : BddAbove {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f} := by
    refine ⟨1, fun t ⟨R₀, hR₀, hc₀, f, hf, ht⟩ => ?_⟩
    rw [ht]; exact (hc₀.2 f (hJR R₀ hR₀ hf)).1
  have hnn : 0 ≤ idealNorm W J w := by
    unfold idealNorm; apply Real.sSup_nonneg
    rintro t ⟨R₀, -, -, f, -, rfl⟩; exact w.nonneg f
  unfold pullback spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R₀, hR₀, hd, hx₀⟩ := hx
    refine ⟨hd.1 (hJR R₀ hR₀ hx₀), le_csSup hbdd ⟨R₀, hR₀, isCenteredAt_of_dominates w R R₀ hc hd, x, hx₀, rfl⟩⟩
  | zero => exact ⟨R.zero_mem, by rw [localSeminorm_zero]; exact hnn⟩
  | add x y _ _ hx hy =>
    refine ⟨R.add_mem hx.1 hy.1, le_trans (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)) (max_le hx.2 hy.2)⟩
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem r.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hx.1)]
    have h1 := (hc.2 _ r.2).1
    calc w.v r * w.v x ≤ 1 * w.v x := mul_le_mul_of_nonneg_right h1 (w.nonneg x)
      _ = w.v x := one_mul _
      _ ≤ _ := hx.2

theorem isMonomiallyBoundedAt_of_pullback_eq_spanIn_singleton {j : ℕ} (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (hJR : ∀ R₀ ∈ F.X, J R₀ ⊆ (R₀ : Set K))
    (w : LocalSeminorm k K) (R : Subalgebra k K) (hc : w.IsCentredAt R) (g : K) (hg : g ∈ boundaryMonoid (pullback F.X F.π) R)
    (hJ : pullback F.X J R = spanIn R {g}) : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsMonomiallyBoundedAt F J R w := by
  have hgJ : g ∈ pullback F.X J R := by rw [hJ]; exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨{g}, by simpa using hg, by simp [hJ], fun m hm => ?_⟩
  rw [Finset.mem_singleton] at hm; rw [hm]
  exact (mem_and_le_idealNorm_of_mem_pullback F.X J hJR w R hc g hgJ).2
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset (R : Subalgebra k K) (S : Set K) (hS : S ⊆ (R : Set K)) : spanIn R S ⊆ (R : Set K) := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := by
  intro x hx; unfold localizationAt; exact Algebra.subset_adjoin (Or.inl hx)

theorem idealSheaf_subset_of_isCoherentIdeal (W : PointSpace k K) (J : IdealSheaf k K) (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) : ∀ R ∈ W, J R ⊆ (R : Set K) := by
  intro R hR
  obtain ⟨⟨s, -, -, hch, hWe⟩, -⟩ := hW
  rw [hWe] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have hsub : spec A ⊆ W := by rw [hWe]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) hsub
  have hRA' := hRA
  obtain ⟨p, -, rfl⟩ := hRA
  rw [hJS _ hRA']
  exact spanIn_subset _ S (fun x hx => le_localizationAt A p (hSA hx))
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem restrictToSubfield_eq_of_restrictsTo (w' : LocalSeminorm k K') (w : LocalSeminorm k K) (h : w'.RestrictsTo w) : restrictToSubfield (K := K) w' = w := by
  obtain ⟨h1, h2⟩ := h
  cases w
  simp only [restrictToSubfield, LocalSeminorm.mk.injEq]
  exact ⟨h1.symm, funext fun f => (h2 f).symm⟩

theorem faithfulSMul_of_isScalarTower [FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective] at *
  rw [IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp ‹_›
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_spanIn_singleton_of_mem_tube {j : ℕ} (F : EquivariantBoundaryVariety k K j) (μ : K) (u : LocalSeminorm k K) (hu : u ∈ F.tube F.X) (hpos : 0 < u.v μ) :
    idealNorm F.X (fun R => spanIn R {μ}) u = u.v μ := by
  obtain ⟨-, -, R₀, hR₀, hc₀⟩ := hu
  have hμ : μ ∈ u.R := by by_contra h; rw [u.junk μ h] at hpos; exact lt_irrefl _ hpos
  apply IsGreatest.csSup_eq
  refine ⟨⟨R₀, hR₀, hc₀, μ, Submodule.subset_span (Set.mem_singleton μ), rfl⟩, ?_⟩
  rintro t ⟨R, -, hc, f, hf, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rw [Subalgebra.smul_def, smul_eq_mul, u.mul _ (hc.1 r.2) _ hμ]
  calc u.v r * u.v μ ≤ 1 * u.v μ := mul_le_mul_of_nonneg_right (hc.2 _ r.2).1 (u.nonneg μ)
    _ = u.v μ := one_mul _
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
