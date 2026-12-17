import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FreeModuloUnits
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LogCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit

universe u

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (b : Fin r → ℤ) : ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, b = q₁ - q₂ := by
  have hb : b ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [h]; trivial
  induction hb using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, Q.add_mem ha hc, b + d, Q.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_add_mem_of_isUnitIn_unitMonomial {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h5 : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E)
    (b : Fin r → ℤ) (hb : IsUnitIn R (unitMonomial e b)) : ∃ f ∈ Q, IsUnitIn R (unitMonomial e f) ∧ b + f ∈ Q := by
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hQ b
  have hEi : IsMonoidIdeal Q {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
    refine ⟨fun x hx => hx.1, fun x hx y hy => ⟨Q.add_mem hx.1 hy, ?_⟩⟩
    have := Q.add_mem hx.2 hy
    rwa [show x + y - q₂ = x - q₂ + y by abel]
  have hmem : unitMonomial e q₁ ∈ monomialSpanOfSet R e {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
    have : unitMonomial e q₁ = unitMonomial e (q₁ - q₂) * unitMonomial e q₂ := by rw [← unitMonomial_add, sub_add_cancel]
    rw [this]; exact mul_mem_spanIn _ hb.1 ⟨q₂, ⟨hq₂, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
  obtain ⟨f, hfQ, hfU, hfE⟩ := (h5 _ hEi q₁ hq₁).1 hmem
  exact ⟨f, hfQ, hfU, by rw [show q₁ - q₂ + f = q₁ + f - q₂ by abel]; exact hfE.2⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_splitting_map_nonneg_of_isFreeModuloUnits {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQ : IsToric Q) {F : Set (Fin r → ℤ)} (hF : IsFace Q F) (hFu : ∀ f ∈ F, IsUnitIn R (unitMonomial e f))
    (hUF : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → q ∈ F)
    (hshift : ∀ b, IsUnitIn R (unitMonomial e b) → ∃ f ∈ Q, IsUnitIn R (unitMonomial e f) ∧ b + f ∈ Q)
    {r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (s : (Fin r' → ℤ) →+ (Fin r → ℤ)) (hs : ∀ x, φ (s x) = x)
    (hker : ∀ x, φ x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂) (hr' : r' = rankModSpan F)
    {n : ℕ} (t : Fin n → Fin r → ℤ) (hfree : IsFreeModuloUnits R Q e t) :
    ∃ (φ' : (Fin r → ℤ) →+ (Fin n → ℤ)) (s' : (Fin n → ℤ) →+ (Fin r → ℤ)), (∀ x, φ' (s' x) = x) ∧
      (∀ x, φ' x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂) ∧ n = rankModSpan F ∧ ∀ b, b ∈ Q.map φ' ↔ ∀ i, 0 ≤ b i := by
  classical
  obtain ⟨htQ, -, hgen0, hind⟩ := hfree
  have unitker : ∀ b, IsUnitIn R (unitMonomial e b) → φ b = 0 := by
    intro b hb
    obtain ⟨f, hfQ, hfU, hbf⟩ := hshift b hb
    have hbfF : b + f ∈ F := hUF _ hbf (by rw [unitMonomial_add]; exact isUnitIn_mul R hb hfU)
    exact (hker b).2 ⟨b + f, hbfF, f, hUF f hfQ hfU, by abel⟩
  let L : (Fin n → ℤ) →+ (Fin r' → ℤ) :=
    { toFun := fun c => ∑ i, c i • φ (t i)
      map_zero' := by simp
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib] }
  have hL : ∀ c, L c = ∑ i, c i • φ (t i) := fun _ => rfl
  have hLnat : ∀ d : Fin n → ℕ, L (fun j => (d j : ℤ)) = φ (∑ i, d i • t i) := by
    intro d; rw [hL, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, natCast_zsmul]
  have hgen : ∀ a ∈ Q, ∃ d : Fin n → ℕ, φ a = L (fun j => (d j : ℤ)) := by
    intro a ha
    obtain ⟨b, hbU, c, rfl⟩ := hgen0 a ha
    exact ⟨c, by rw [hLnat, map_add, unitker b hbU, zero_add]⟩
  have hinjN : ∀ d d' : Fin n → ℕ, L (fun j => (d j : ℤ)) = L (fun j => (d' j : ℤ)) → d = d' := by
    intro d d' h
    rw [hLnat, hLnat, ← sub_eq_zero, ← map_sub] at h
    obtain ⟨f₁, h₁, f₂, h₂, hf⟩ := (hker _).1 h
    refine hind d d' f₂ f₁ (hFu f₂ h₂) (hFu f₁ h₁) ?_
    rw [← sub_eq_zero, show f₂ + ∑ i, d i • t i - (f₁ + ∑ i, d' i • t i) =
      (∑ i, d i • t i - ∑ i, d' i • t i) - (f₁ - f₂) by abel, hf, sub_self]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
    have hx' : x = (fun j => ((x j).toNat : ℤ)) - (fun j => ((-x j).toNat : ℤ)) := by
      ext j; simp only [Pi.sub_apply]; exact (Int.toNat_sub_toNat_neg (x j)).symm
    rw [hx', map_sub, sub_eq_zero] at hx
    have := hinjN _ _ hx
    rw [hx']; ext j
    have hj := congrFun this j
    simp only [Pi.sub_apply, Pi.zero_apply]; rw [hj, sub_self]
  have hsurj : Function.Surjective L := by
    have hcl : AddSubgroup.closure ((Q.map φ : AddSubmonoid (Fin r' → ℤ)) : Set (Fin r' → ℤ)) ≤ L.range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ := hgen a ha
      exact ⟨_, hd.symm⟩
    rw [(isToric_map_of_ker_eq_face_sub hQ hF φ s hs hker).2.2] at hcl
    intro y; exact hcl (AddSubgroup.mem_top y)
  let M : (Fin n → ℤ) ≃+ (Fin r' → ℤ) := AddEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hM : ∀ c, M.symm (L c) = c := fun c => M.symm_apply_apply c
  have hn : n = r' := by
    have := M.toIntLinearEquiv.finrank_eq
    simpa [Module.finrank_fin_fun] using this
  refine ⟨(M.symm : (Fin r' → ℤ) →+ (Fin n → ℤ)).comp φ, s.comp L, fun x => ?_, fun x => ?_, hn.trans hr', fun b => ?_⟩
  · show M.symm (φ (s (L x))) = x
    rw [hs, hM]
  · show M.symm (φ x) = 0 ↔ _
    rw [AddEquiv.map_eq_zero_iff]; exact hker x
  · constructor
    · rintro ⟨a, ha, rfl⟩ i
      obtain ⟨d, hd⟩ := hgen a ha
      show 0 ≤ M.symm (φ a) i
      rw [hd, hM]; exact Nat.cast_nonneg _
    · intro hb
      refine ⟨∑ i, (b i).toNat • t i, Q.sum_mem fun i _ => Q.nsmul_mem (htQ i) _, ?_⟩
      show M.symm (φ _) = b
      rw [← hLnat, hM]; ext j; exact Int.toNat_of_nonneg (hb j)

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LogCoordinates
