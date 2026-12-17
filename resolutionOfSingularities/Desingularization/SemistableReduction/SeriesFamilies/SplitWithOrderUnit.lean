import Desingularization.SemistableReduction.SeriesFamilies.LatticeFiberRepresentatives
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits
open Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

theorem fg_comap_subtype {Λ : Type} [AddCommGroup Λ] (T : AddSubgroup Λ) (P : AddSubmonoid Λ)
    (hPT : ∀ x ∈ P, x ∈ T) (hfg : P.FG) : (P.comap T.subtype).FG := by
  classical
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  rw [AddSubmonoid.fg_iff]
  refine ⟨T.subtype ⁻¹' (s : Set Λ), le_antisymm ?_ ?_,
    s.finite_toSet.preimage (fun a _ b _ h => Subtype.ext h)⟩
  · rw [AddSubmonoid.closure_le]; intro x hx
    show (x : Λ) ∈ P
    rw [← hs]; exact AddSubmonoid.subset_closure hx
  · intro x hx
    have hx' : (x : Λ) ∈ AddSubmonoid.closure (s : Set Λ) := by rw [hs]; exact hx
    suffices H : ∀ y (hy : y ∈ AddSubmonoid.closure (s : Set Λ)) (hyT : y ∈ T),
        (⟨y, hyT⟩ : T) ∈ AddSubmonoid.closure (T.subtype ⁻¹' (s : Set Λ)) from H _ hx' x.2
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => intro hyT; exact AddSubmonoid.subset_closure hy
    | zero => intro _; exact zero_mem _
    | add y z hy hz ihy ihz =>
      intro _
      have hyT := hPT y (hs ▸ hy)
      have hzT := hPT z (hs ▸ hz)
      exact add_mem (ihy hyT) (ihz hzT)

theorem exists_addEquiv_fin_int {Λ₀ : Type} [AddCommGroup Λ₀] [Module.Free ℤ Λ₀] [Module.Finite ℤ Λ₀]
    (T : AddSubgroup Λ₀) : ∃ n : ℕ, Nonempty (T ≃+ (Fin n → ℤ)) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ₀) (AddSubgroup.toIntSubmodule T)
  let e0 : T ≃+ AddSubgroup.toIntSubmodule T :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  exact ⟨n, ⟨e0.trans b.equivFun.toAddEquiv⟩⟩

theorem isSplitWithOrderUnit_of_addEquiv_fin {Λ' Λ'' ι : Type} [AddCommGroup Λ'] [AddCommGroup Λ''] [Fintype ι] {n : ℕ}
    (e : Λ' ≃+ Λ'' × (ι → ℤ)) (e'' : Λ'' ≃+ (Fin n → ℤ)) (P : AddSubmonoid Λ'') (hfg : P.FG)
    (hgen : ∀ x : Λ'', ∃ a ∈ P, ∃ b ∈ P, x = a - b) (Q' : Set Λ')
    (hQ : ∀ x, x ∈ Q' ↔ ∃ m : ℕ, 0 < m ∧ (e (m • x)).1 ∈ P ∧ ∀ j, 0 ≤ (e (m • x)).2 j) (a₀ : Λ')
    (h2 : (e a₀).2 = 0) (h1 : (e a₀).1 ∈ P) (hu : ∀ a ∈ P, ∃ N : ℕ, N • (e a₀).1 - a ∈ P) :
    IsSplitWithOrderUnit Q' a₀ := by
  classical
  let eι : (ι → ℤ) ≃+ (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun t => t ∘ (Fintype.equivFin ι).symm, invFun := fun s => s ∘ Fintype.equivFin ι,
      left_inv := fun t => by funext j; simp, right_inv := fun s => by funext j; simp,
      map_add' := fun _ _ => rfl }
  let ψ : Λ' ≃+ (Fin n → ℤ) × (Fin (Fintype.card ι) → ℤ) := e.trans (AddEquiv.prodCongr e'' eι)
  have hψ1 : ∀ x, (ψ x).1 = e'' (e x).1 := fun _ => rfl
  have hψ2 : ∀ x j, (ψ x).2 j = (e x).2 ((Fintype.equivFin ι).symm j) := fun _ _ => rfl
  let P' : AddSubmonoid (Fin n → ℤ) := P.map e''.toAddMonoidHom
  have hP' : ∀ z, z ∈ P' ↔ e''.symm z ∈ P := fun z => AddSubmonoid.mem_map_equiv
  refine ⟨n, Fintype.card ι, ψ, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation P', Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ (hfg.map _), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro z _
    obtain ⟨a, ha, b, hb, hz⟩ := hgen (e''.symm z)
    have : z = e'' a - e'' b := by rw [← map_sub, ← hz]; simp
    rw [this]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by simpa using ha))))
      (AddSubgroup.subset_closure (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by simpa using hb))))
  · intro x
    rw [hQ, hψ1, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation]
    constructor
    · rintro ⟨m, hm, hP, hnn⟩
      refine ⟨⟨m, hm, (hP' _).2 ?_⟩, fun j => ?_⟩
      · rw [← map_nsmul, AddEquiv.symm_apply_apply]; rwa [map_nsmul] at hP
      · rw [hψ2]
        have := hnn ((Fintype.equivFin ι).symm j)
        rw [map_nsmul, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
        exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).1 this
    · rintro ⟨⟨m, hm, hP⟩, hnn⟩
      refine ⟨m, hm, ?_, fun j => ?_⟩
      · rw [hP', ← map_nsmul, AddEquiv.symm_apply_apply] at hP; rwa [map_nsmul]
      · have := hnn (Fintype.equivFin ι j)
        rw [hψ2, Equiv.symm_apply_apply] at this
        rw [map_nsmul, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul]
        exact mul_nonneg (by positivity) this
  · funext j; rw [hψ2, h2]; rfl
  · exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((hP' _).2 (by rw [hψ1]; simpa using h1))
  · rintro a ⟨m, hm, ha⟩
    rw [hP'] at ha
    obtain ⟨N, hN⟩ := hu _ (show m • e''.symm a ∈ P by rwa [map_nsmul] at ha)
    refine ⟨N, m, hm, (hP' _).2 ?_⟩
    rw [hψ1, map_nsmul, map_sub, map_nsmul, AddEquiv.symm_apply_apply]
    exact nsmul_sub_mem_of_sub_nsmul_mem P h1 hm hN

theorem isSplitWithOrderUnit_of_addSubgroup {Λ₀ : Type} [AddCommGroup Λ₀] [Module.Free ℤ Λ₀] [Module.Finite ℤ Λ₀] {Λ' ι : Type}
    [AddCommGroup Λ'] [Fintype ι] (T : AddSubgroup Λ₀) (e : Λ' ≃+ T × (ι → ℤ)) (P : AddSubmonoid Λ₀)
    (hPT : ∀ x ∈ P, x ∈ T) (hfg : P.FG) (hgen : ∀ x ∈ T, ∃ a ∈ P, ∃ b ∈ P, x = a - b) (Q' : Set Λ')
    (hQ : ∀ x, x ∈ Q' ↔ ∃ m : ℕ, 0 < m ∧ ((e (m • x)).1 : Λ₀) ∈ P ∧ ∀ j, 0 ≤ (e (m • x)).2 j) (a₀ : Λ')
    (h2 : (e a₀).2 = 0) (h1 : ((e a₀).1 : Λ₀) ∈ P)
    (hu : ∀ a ∈ P, ∃ N : ℕ, N • ((e a₀).1 : Λ₀) - a ∈ P) : IsSplitWithOrderUnit Q' a₀ := by
  obtain ⟨n, ⟨e''⟩⟩ := exists_addEquiv_fin_int T
  refine isSplitWithOrderUnit_of_addEquiv_fin e e'' (P.comap T.subtype) (fg_comap_subtype T P hPT hfg) ?_ Q' hQ a₀ h2 h1 ?_
  · intro x
    obtain ⟨a, ha, b, hb, hx⟩ := hgen x x.2
    exact ⟨⟨a, hPT a ha⟩, ha, ⟨b, hPT b hb⟩, hb, Subtype.ext hx⟩
  · intro a ha
    obtain ⟨N, hN⟩ := hu a ha
    exact ⟨N, hN⟩

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits
