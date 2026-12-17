import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SpanInIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial

def nonnegOrthant (s : ℕ) : AddSubmonoid (Fin s → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  zero_mem' := fun _ => le_refl 0
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)

theorem nonnegOrthant_fg (s : ℕ) : (nonnegOrthant s).FG := by
  classical
  let generators := Finset.univ.image (fun i => (Pi.single i 1 : Fin s → ℤ))
  refine (AddSubmonoid.fg_iff _).2 ⟨↑generators, le_antisymm ?_ ?_, generators.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro a ha
    simp only [generators, Finset.coe_image, Finset.coe_univ, Set.image_univ] at ha
    obtain ⟨i, rfl⟩ := ha
    intro j
    by_cases h : j = i <;> simp [h]
  · intro a ha
    have e : a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin s → ℤ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Fintype.sum_eq_single j (fun i hi => by simp [Pi.single_eq_of_ne (Ne.symm hi)])]
      simp [Int.toNat_of_nonneg (ha j)]
    rw [e]
    refine AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _
    simp [generators]

theorem mem_nonnegOrthant_of_nsmul_mem (s : ℕ) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ nonnegOrthant s → a ∈ nonnegOrthant s := by
  intro a n hn h i
  have h1 := h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h1
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

theorem closure_nonnegOrthant_eq_top (s : ℕ) : AddSubgroup.closure (nonnegOrthant s : Set (Fin s → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have e : a = (fun i => max (a i) 0) - (fun i => max (-a i) 0) := by
    funext i
    simp only [Pi.sub_apply]
    omega
  rw [e]
  refine AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.subset_closure ?_)
  · intro i
    exact le_max_right _ _
  · intro i
    exact le_max_right _ _

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
