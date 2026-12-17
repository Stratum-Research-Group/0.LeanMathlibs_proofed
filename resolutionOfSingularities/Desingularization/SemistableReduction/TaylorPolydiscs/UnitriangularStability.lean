import Desingularization.SemistableReduction.TaylorPolydiscs.ReductionIndependence
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {κ A : Type*} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]

lemma apply_mem_span_of_unitriangular (Γ : Subgroup (A ≃ₐ[κ] A)) (a : ℕ → A)
    (htri : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) (N : ℕ) (g)
    (hg : g ∈ Γ) {w : A} (hw : w ∈ Submodule.span κ (a '' Set.Iio N)) :
    g w ∈ Submodule.span κ (a '' Set.Iio N) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have h1 := htri g hg s
    have h2 : Submodule.span κ (a '' Set.Iio s) ≤ Submodule.span κ (a '' Set.Iio N) :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hs)))
    have e : g (a s) = (g (a s) - a s) + a s := by abel
    rw [e]
    exact Submodule.add_mem _ (h2 h1) (Submodule.subset_span ⟨s, hs, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

lemma eq_top_of_stable_of_unitriangular (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    (hden : ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) (Ah : Subalgebra κ A)
    (hstab : ∀ g ∈ Γ, ∀ d ∈ Ah, g d ∈ Ah)
    (hfam : ∀ f : A, ∃ (a : ℕ → A) (N : ℕ),
      (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) ∧
        f ∈ Submodule.span κ (a '' Set.Iio N))
    (hfrac : ∀ f : A, ∃ q ∈ Ah, q ≠ 0 ∧ q * f ∈ Ah) : Ah = ⊤ := by
  classical
  rw [eq_top_iff]; intro f _
  obtain ⟨a', N', htri', hf⟩ := hfam f
  set U' := Submodule.span κ (a' '' Set.Iio N')
  let I : Submodule κ A :=
    { carrier := {d | d ∈ Ah ∧ ∀ w ∈ U', d * w ∈ Ah}
      add_mem' := fun {x y} hx hy => ⟨Ah.add_mem hx.1 hy.1, fun w hw => by
        rw [add_mul]; exact Ah.add_mem (hx.2 w hw) (hy.2 w hw)⟩
      zero_mem' := ⟨Ah.zero_mem, fun w _ => by rw [zero_mul]; exact Ah.zero_mem⟩
      smul_mem' := fun c {x} hx => ⟨Ah.smul_mem hx.1 c, fun w hw => by
        rw [smul_mul_assoc]; exact Ah.smul_mem (hx.2 w hw) c⟩ }
  choose q hqA hq0 hqf using hfrac
  set d0 := ∏ s ∈ Finset.range N', q (a' s)
  have hd0A : d0 ∈ Ah := Subalgebra.prod_mem _ fun s _ => hqA _
  have hd0 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hq0 _
  have hd0I : d0 ∈ I := by
    refine ⟨hd0A, fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have hsr : s ∈ Finset.range N' := Finset.mem_range.2 hs
      show (∏ t ∈ Finset.range N', q (a' t)) * a' s ∈ Ah
      rw [← Finset.prod_erase_mul (Finset.range N') (fun t => q (a' t)) hsr, mul_assoc]
      exact Ah.mul_mem (Subalgebra.prod_mem _ fun t _ => hqA _) (hqf _)
    | zero => rw [mul_zero]; exact Ah.zero_mem
    | add x y _ _ h1 h2 => rw [mul_add]; exact Ah.add_mem h1 h2
    | smul c x _ h1 => rw [mul_smul_comm]; exact Ah.smul_mem h1 c
  have hIst : ∀ g ∈ Γ, ∀ d ∈ I, g d ∈ I := by
    intro g hg d hd
    refine ⟨hstab g hg d hd.1, fun w hw => ?_⟩
    have hw' : g⁻¹ w ∈ U' := apply_mem_span_of_unitriangular Γ a' htri' N' g⁻¹ (Γ.inv_mem hg) hw
    have hm := hstab g hg _ (hd.2 _ hw')
    rwa [map_mul, show g (g⁻¹ w) = w from by
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]] at hm
  obtain ⟨a'', N'', htri'', hd0'⟩ := hfam d0
  set U'' := Submodule.span κ (a'' '' Set.Iio N'')
  let T : Set (A →ₗ[κ] A) := {φ | ∃ g ∈ Γ, φ = g.toLinearMap}
  obtain ⟨u, hu, hu0, hfix⟩ := exists_ne_zero_forall_apply_eq_self_of_unitriangular a'' T
    (by rintro _ ⟨g, hg, rfl⟩ s; exact htri'' g hg s) (I ⊓ U'') N'' inf_le_right
    (by rw [Submodule.ne_bot_iff]; exact ⟨d0, ⟨hd0I, hd0'⟩, hd0⟩)
    (by rintro _ ⟨g, hg, rfl⟩ x hx
        exact ⟨hIst g hg x hx.1, apply_mem_span_of_unitriangular Γ a'' htri'' N'' g hg hx.2⟩)
  have hfix' : ∀ g ∈ Γ, g u = u := fun g hg => hfix _ ⟨g, hg, rfl⟩
  have hcu := eq_algebraMap_of_forall_apply_eq_self Γ o hden hfix'
  have hou : o u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hcu; exact hu0 hcu
  have key : ∀ c : κ, c ≠ 0 → c⁻¹ • algebraMap κ A c = 1 := fun c hc => by
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have h1I : (1 : A) ∈ I := by
    have e := key (o u) hou
    rw [← hcu] at e
    rw [← e]; exact I.smul_mem _ hu.1
  have hfin := h1I.2 f hf
  rwa [one_mul] at hfin

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
