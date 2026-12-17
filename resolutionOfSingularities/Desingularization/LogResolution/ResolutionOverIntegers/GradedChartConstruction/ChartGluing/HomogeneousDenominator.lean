import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.ChartLiftGradedProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace HomogeneousCommonDenominator

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_eq_of_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) {f : K} (hf : f ∈ localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ f * (s : K) = a := by
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem)
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, hxs⟩ := hx
    obtain ⟨b, t, ht, hyt⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hxs, ← hyt]; ring

theorem isUnitIn_localizationAt_of_not_mem (A : Subalgebra k K) (p : Ideal A) {s : A} (hs : s ∉ p) : IsUnitIn (localizationAt A p) (s : K) := by
  refine ⟨Algebra.subset_adjoin (Or.inl s.2), fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem), Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩

theorem component_mem_of_iSupIndep {ι : Type*} [DecidableEq ι] (p : ι → Submodule k K) (hp : iSupIndep p) (A : Subalgebra k K)
    (hA : Subalgebra.toSubmodule A ≤ ⨆ i, p i ⊓ Subalgebra.toSubmodule A)
    (f : Π₀ i, p i) (hf : DFinsupp.lsum ℕ (fun i => (p i).subtype) f ∈ A) (i : ι) : ((f i : p i) : K) ∈ A := by
  obtain ⟨g, hg⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ _).1 (hA hf)
  let ι' : ∀ i, ↥(p i ⊓ Subalgebra.toSubmodule A) →ₗ[k] p i := fun i => Submodule.inclusion inf_le_left
  have hlin : (DFinsupp.lsum ℕ (fun i => (p i).subtype)).comp (DFinsupp.mapRange.linearMap ι') =
      DFinsupp.lsum ℕ (fun i => (p i ⊓ Subalgebra.toSubmodule A).subtype) := by
    ext i x
    simp [ι']
  have key : DFinsupp.mapRange.linearMap ι' g = f := by
    apply hp.dfinsupp_lsum_injective
    rw [← hg, ← hlin]
    rfl
  rw [← key]
  simpa [ι'] using (g i).2.2

theorem component_mul_mem_of_sum_mul_mem {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (hA : G.IsHomogeneous A) {v : Fin l → ℤ} {y : K}
    (hy : y ∈ G.pc v) (g : Π₀ u, ↥(G.pc u ⊓ Subalgebra.toSubmodule A))
    (hg : DFinsupp.lsum ℕ (fun u => (G.pc u ⊓ Subalgebra.toSubmodule A).subtype) g * y ∈ A) (u : Fin l → ℤ) :
    ((g u : _) : K) * y ∈ A := by
  classical
  let p : (Fin l → ℤ) → Submodule k K := fun u => G.pc (u + v)
  have hp : iSupIndep p := G.indep.comp (add_left_injective v)
  have hA' : Subalgebra.toSubmodule A ≤ ⨆ u, p u ⊓ Subalgebra.toSubmodule A := by
    refine hA.trans (le_of_eq ?_)
    exact ((Equiv.addRight v).iSup_comp (g := fun u => G.pc u ⊓ Subalgebra.toSubmodule A)).symm
  let φ : ∀ u, ↥(G.pc u ⊓ Subalgebra.toSubmodule A) →ₗ[k] p u := fun u =>
    ((LinearMap.mulRight k y).comp (G.pc u ⊓ Subalgebra.toSubmodule A).subtype).codRestrict (p u)
      (fun x => G.mul u v _ y x.2.1 hy)
  have hlin : (DFinsupp.lsum ℕ (fun u => (p u).subtype)).comp (DFinsupp.mapRange.linearMap φ) =
      (LinearMap.mulRight k y).comp
        (DFinsupp.lsum ℕ (fun u => (G.pc u ⊓ Subalgebra.toSubmodule A).subtype)) := by
    ext u x
    simp only [φ, LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.mapRange.linearMap_apply,
      DFinsupp.mapRange_single, DFinsupp.lsum_single]
    rfl
  have h := component_mem_of_iSupIndep p hp A hA' (DFinsupp.mapRange.linearMap φ g) (by
    have := congrArg (fun F => F g) hlin
    simp only [LinearMap.comp_apply] at this
    rw [this]; exact hg) u
  exact h

theorem exists_homogeneous_denominator {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (hA : G.IsHomogeneous A) (q : Ideal A) (hq : q.IsPrime)
    {v : Fin l → ℤ} {y : K} (hy : y ∈ G.pc v) (hyR : y ∈ localizationAt A q) :
    ∃ (b : A) (w : Fin l → ℤ), (b : K) ∈ G.pc w ∧ b ∉ q ∧ y * b ∈ A := by
  classical
  obtain ⟨a, s, hs, hys⟩ := exists_mul_eq_of_mem_localizationAt A q hq hyR
  obtain ⟨g, hg⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ _).1 (hA s.2)
  by_contra hno
  push Not at hno
  have hall : ∀ u, (⟨((g u : _) : K), (g u).2.2⟩ : A) ∈ q := by
    intro u
    by_contra hu
    have := hno ⟨_, (g u).2.2⟩ u (g u).2.1 hu
    exact this (by rw [mul_comm]; exact component_mul_mem_of_sum_mul_mem G A hA hy g (by rw [hg, mul_comm, hys]; exact a.2) u)
  let Q : Submodule k K := (q.restrictScalars k).map A.val.toLinearMap
  have hsQ : (s : K) ∈ Q := by
    rw [← hg, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    refine dfinsuppSum_mem Q g _ (fun u _ => ?_)
    exact ⟨_, hall u, rfl⟩
  obtain ⟨a', ha', he⟩ := hsQ
  exact hs (by
    have : a' = s := Subtype.ext he
    rw [← this]; exact ha')

def IsHomogeneousNotMemIdeal {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (q : Ideal A) (b : K) : Prop :=
  ∃ hb : b ∈ A, (∃ w, b ∈ G.pc w) ∧ (⟨b, hb⟩ : A) ∉ q

theorem isHomogeneousNotMemIdeal_one {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime) :
    IsHomogeneousNotMemIdeal G A q 1 :=
  ⟨A.one_mem, ⟨0, G.one⟩, fun h => hq.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩

theorem isHomogeneousNotMemIdeal_mul {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime) {b c : K}
    (hb : IsHomogeneousNotMemIdeal G A q b) (hc : IsHomogeneousNotMemIdeal G A q c) : IsHomogeneousNotMemIdeal G A q (b * c) := by
  obtain ⟨hbA, ⟨w, hw⟩, hbq⟩ := hb
  obtain ⟨hcA, ⟨w', hw'⟩, hcq⟩ := hc
  refine ⟨A.mul_mem hbA hcA, ⟨w + w', G.mul w w' b c hw hw'⟩, fun h => ?_⟩
  have : (⟨b * c, A.mul_mem hbA hcA⟩ : A) = ⟨b, hbA⟩ * ⟨c, hcA⟩ := rfl
  rw [this] at h
  exact (hq.mem_or_mem h).elim hbq hcq

def awaySubalgebra (A : Subalgebra k K) (b : K) (hb : b ∈ A) : Subalgebra k K where
  carrier := {y | ∃ e : ℕ, y * b ^ e ∈ A}
  mul_mem' := by
    rintro y z ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [pow_add, show y * z * (b ^ e * b ^ f) = (y * b ^ e) * (z * b ^ f) by ring]
    exact A.mul_mem he hf
  add_mem' := by
    rintro y z ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [pow_add, show (y + z) * (b ^ e * b ^ f) = (y * b ^ e) * b ^ f + (z * b ^ f) * b ^ e by ring]
    exact A.add_mem (A.mul_mem he (A.pow_mem hb f)) (A.mul_mem hf (A.pow_mem hb e))
  algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem r⟩

theorem mem_awaySubalgebra_mul (A : Subalgebra k K) {b c y : K} (hb : b ∈ A) (hc : c ∈ A) (hy : y ∈ awaySubalgebra A b hb) :
    y ∈ awaySubalgebra A (b * c) (A.mul_mem hb hc) := by
  obtain ⟨e, he⟩ := hy
  exact ⟨e, by rw [mul_pow, ← mul_assoc]; exact A.mul_mem he (A.pow_mem hc e)⟩

theorem exists_common_isHomogeneousNotMemIdeal {l : ℕ} (G : TorusGrading k K l) (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (z : ι → K)
    (h : ∀ i ∈ s, ∃ b, ∃ hb : IsHomogeneousNotMemIdeal G A q b, z i ∈ awaySubalgebra A b hb.1) :
    ∃ b, ∃ hb : IsHomogeneousNotMemIdeal G A q b, ∀ i ∈ s, z i ∈ awaySubalgebra A b hb.1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, isHomogeneousNotMemIdeal_one G A q hq, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨b * c, isHomogeneousNotMemIdeal_mul G A q hq hb hc, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · obtain ⟨e, he⟩ := mem_awaySubalgebra_mul A hc.1 hb.1 hcj
      exact ⟨e, by rw [mul_comm b c]; exact he⟩
    · exact mem_awaySubalgebra_mul A hb.1 hc.1 (hbs i hi)

end HomogeneousCommonDenominator

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.HomogeneousCommonDenominator in
theorem existsHomogeneousDenominator : ExistsHomogeneousDenominator.{u} := by
  intro k K' _ _ _ l G A₁ A₂ R hC hI₁ hI₂ hR₁ hR₂
  classical
  obtain ⟨q₁, hq₁, rfl⟩ := hR₁
  obtain ⟨q₂, _, hR⟩ := hR₂
  have hA₂R : A₂ ≤ localizationAt A₁ q₁ := by
    rw [hR]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hel : ∀ x ∈ A₂, ∃ b, ∃ hb : IsHomogeneousNotMemIdeal G A₁ q₁ b, x ∈ awaySubalgebra A₁ b hb.1 := by
    intro x hx
    obtain ⟨g, hg⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ _).1 (hI₂ hx)
    obtain ⟨b, hb, hbs⟩ := exists_common_isHomogeneousNotMemIdeal G A₁ q₁ hq₁ g.support (fun u => ((g u : _) : K')) (fun u _ => by
      obtain ⟨c, w, hcw, hcq, hyc⟩ := exists_homogeneous_denominator G A₁ hI₁ q₁ hq₁ (g u).2.1 (hA₂R (g u).2.2)
      exact ⟨c, ⟨c.2, ⟨w, hcw⟩, hcq⟩, 1, by rw [pow_one]; exact hyc⟩)
    refine ⟨b, hb, ?_⟩
    rw [← hg, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
    exact dfinsuppSum_mem (Subalgebra.toSubmodule (awaySubalgebra A₁ b hb.1)) g _
      (fun u hu => hbs u (DFinsupp.mem_support_iff.2 hu))
  obtain ⟨t, ht⟩ := hC.1
  obtain ⟨b, hb, hbt⟩ := exists_common_isHomogeneousNotMemIdeal G A₁ q₁ hq₁ t id (fun x hx => hel x (ht ▸ Algebra.subset_adjoin hx))
  obtain ⟨w, hw⟩ := hb.2.1
  refine ⟨b, w, hb.1, hw, isUnitIn_localizationAt_of_not_mem A₁ q₁ hb.2.2, fun y hy => ?_⟩
  have hle : A₂ ≤ awaySubalgebra A₁ b hb.1 := by
    rw [← ht]; exact Algebra.adjoin_le (fun x hx => hbt x hx)
  obtain ⟨e, he⟩ := hle hy
  exact ⟨_, he, e, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
