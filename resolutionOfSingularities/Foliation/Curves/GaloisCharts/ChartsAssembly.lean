import Foliation.Curves.GaloisCharts.OrbifoldChartOfPiece

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

theorem mem_localizationSet_self (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K)
    (P : Ideal A) (hP : P.IsPrime) : ∀ a ∈ A, a ∈ localizationSet k A P := fun a ha =>
  ⟨⟨a, ha⟩, 1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1), by simp⟩

theorem chartSubstepsImplyOrbifoldChartModel : ChartSubstepsImplyOrbifoldChartModel.{u} := by
  intro h1 h2a h2b h3a h12 h4b h4c h5b h6p h6c h6s h6d h6i h7 hEQ k K _ _ _ _ D hD sX AX hXc hXs hXsm sW AW hRa
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨R, hR⟩ := exists_isFunctorialEquivariantResolutionRule hEQ
  obtain ⟨hWc, hWn, hWd, hWi, m, hQC, hVL⟩ := hRa
  have hm : 0 < m := hQC.1
  have hW : IsPartialResolutionSetup k D AW AX m := ⟨hXc, hXs, hWc, hWn, hWd, hWi, hQC, hVL⟩
  obtain ⟨T, A, G, l, -, hPc, hcov⟩ := h1 k K D hD sX AX sW AW m hW
  have hpm := fun t => exists_galoisChart_smoothAwayCover_logCanonical R hR h2a h2b h3a h12 h4b h4c h5b h6d k K D hD AX AW m hW hXsm hm (A t) (G t) (l t)
    (hPc t)
  choose g ζ DL n E n' hh hGC hg0 hl0 hDL hmem hB using hpm
  have hFG : ∀ t, (integralClosureIn k (A t) (ChartSplittingField K m (G t))).FG := fun t =>
    (h2a k K (ChartSplittingField K m (G t)) (A t) (hPc t).1 (hPc t).2.1 (hPc t).2.2.1).1
  have hG0 : ∀ t, G t ≠ 0 := by
    intro t h0
    have h1 := (hGC t).2.2.2.1
    have h2 : algebraMap K (ChartSplittingField K m (G t)) (G t) = 0 := by
      rw [map_eq_zero_iff _ (algebraMap K _).injective]; exact h0
    rw [h2] at h1
    exact hg0 t (pow_eq_zero_iff hm.ne' |>.1 h1)

  let J : Type := Σ t : Fin T, Σ q : Fin (n t), Fin (n' t q)
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Bsub : (j : J) → Subalgebra k (ChartSplittingField K m (G j.1)) := fun j =>
    awaySubalgebra k (E j.1 j.2.1) (hh j.1 j.2.1 j.2.2 : ChartSplittingField K m (G j.1))
  let A2 : Fin (Fintype.card J) → Subalgebra k K := fun i => comapBaseField k K (Bsub (eJ.symm i))
  have hS6 : ∀ j : J, (comapBaseField k K (Bsub j)).FG ∧ HasFractionField k (comapBaseField k K (Bsub j)) ∧
      ∀ Rr : Subalgebra k K, IsLocalRingOfPiece k (comapBaseField k K (Bsub j)) Rr ↔
        ∃ O, IsLocalRingOfPiece k (Bsub j) O ∧ Rr = comapBaseField k K O := fun j =>
    h6p k K (ChartSplittingField K m (G j.1)) (Bsub j) (hB j.1 j.2.1 j.2.2).2.1 (hB j.1 j.2.1 j.2.2).2.2.1
      (hB j.1 j.2.1 j.2.2).2.2.2.2.2.1

  have locW : ∀ Rr : Subalgebra k K, IsLocalRingOfModel k A2 Rr ↔
      ∃ t, ∃ O ∈ resolutionLocalRings R k (integralClosureIn k (A t) (ChartSplittingField K m (G t))) (hFG t), Rr = comapBaseField k K O := by
    intro Rr
    constructor
    · rintro ⟨i, P, hP, hRr⟩
      obtain ⟨O, hO, rfl⟩ := ((hS6 (eJ.symm i)).2.2 Rr).1 ⟨P, hP, hRr⟩
      exact ⟨(eJ.symm i).1, O, (hmem _ (hFG _) O).2 ⟨_, _, hO⟩, rfl⟩
    · rintro ⟨t, O, hO, rfl⟩
      obtain ⟨q, r, hqr⟩ := (hmem t (hFG t) O).1 hO
      have h2 := ((hS6 ⟨t, q, r⟩).2.2 (comapBaseField k K O)).2 ⟨O, hqr, rfl⟩
      obtain ⟨P, hP, hPe⟩ := h2
      refine ⟨eJ ⟨t, q, r⟩, ?_⟩
      have h3 : A2 (eJ ⟨t, q, r⟩) = comapBaseField k K (Bsub ⟨t, q, r⟩) :=
        congrArg (fun x => comapBaseField k K (Bsub x)) (eJ.symm_apply_apply _)
      rw [h3]
      exact ⟨P, hP, hPe⟩

  have hvc : IsValuativelyComplete k A2 := by
    intro V hV
    obtain ⟨Rw, hRw, hdw⟩ := hWc.2.2 V hV
    obtain ⟨t, P, hP, hPe⟩ := hcov Rw hRw
    have hAV : (A t : Set K) ⊆ V := fun a ha => hdw.1 (by
      show a ∈ (Rw : Set K)
      rw [hPe]; exact mem_localizationSet_self k (A t) P hP a ha)
    obtain ⟨O, hO, hdO⟩ := h6c R hR k K (ChartSplittingField K m (G t)) (A t) (hPc t).1 (hPc t).2.1 (hPc t).2.2.1 (hFG t) V hV hAV
    exact ⟨comapBaseField k K O, (locW _).2 ⟨t, O, hO, rfl⟩, hdO⟩
  have hmd : IsModelData k A2 := by
    refine ⟨?_, fun i => ⟨(hS6 (eJ.symm i)).1, (hS6 (eJ.symm i)).2.1⟩⟩
    obtain ⟨_, ⟨i, _⟩, _⟩ := hvc ⊤ (fun c => ValuationSubring.mem_top _)
    exact Fin.pos i
  have hsep : IsSeparatedModel k A2 := by
    intro V hV R₁ R₂ hR₁ hR₂ hd₁ hd₂
    obtain ⟨t₁, O₁, hO₁, rfl⟩ := (locW R₁).1 hR₁
    obtain ⟨t₂, O₂, hO₂, rfl⟩ := (locW R₂).1 hR₂
    exact h6s R hR k K (ChartSplittingField K m (G t₁)) (ChartSplittingField K m (G t₂)) D hD sX AX sW AW m hW (A t₁) (G t₁) (l t₁) (hPc t₁)
      (g t₁) (ζ t₁) (hGC t₁) (hFG t₁) (A t₂) (G t₂) (l t₂) (hPc t₂) (g t₂) (ζ t₂) (hGC t₂) (hFG t₂)
      O₁ hO₁ O₂ hO₂ V hV hd₁ hd₂
  have hdom : ModelDominates k A2 AW := by
    intro Rr hRr
    obtain ⟨t, O, hO, rfl⟩ := (locW Rr).1 hRr
    exact h6d R hR k K (ChartSplittingField K m (G t)) AW (A t) (hPc t).1 (hPc t).2.1 (hPc t).2.2.1 (hPc t).2.2.2.1 (hFG t) O hO
  have hiso : IsIsoOverLogCanonicalLocus k D A2 AX := by
    constructor
    · intro O hO hlc
      obtain ⟨t, hOt⟩ := hcov O (hWi.1 O hO hlc)
      obtain ⟨O', hO', hO'e⟩ := (h6i R hR k K (ChartSplittingField K m (G t)) D hD sX AX sW AW m hW hXsm (A t) (G t) (l t) (hPc t)
        (g t) (ζ t) (hGC t) (hFG t)).1 O hO hlc hOt
      exact (locW O).2 ⟨t, O', hO', hO'e.symm⟩
    · intro O' O hO' hO hlc hd
      obtain ⟨t, Ob, hOb, rfl⟩ := (locW O').1 hO'
      exact (h6i R hR k K (ChartSplittingField K m (G t)) D hD sX AX sW AW m hW hXsm (A t) (G t) (l t) (hPc t)
        (g t) (ζ t) (hGC t) (hFG t)).2 Ob hOb O hO hlc hd

  choose _ hfg hfrac hsm hζB hgal θ hθ hlc using hB
  have hch := fun j : J =>
    exists_orbifoldChart_smooth_logCanonical h7 k K (ChartSplittingField K m (G j.1)) D m (G j.1) (g j.1) (ζ j.1) hm (hG0 j.1) (hGC j.1).2.2.2.1
      (hGC j.1).2.2.2.2.1 (hGC j.1).2.2.2.2.2.1 (DL j.1) (hDL j.1) _
      (mul_ne_zero (inv_ne_zero (hg0 j.1)) (hl0 j.1)) (Bsub j) (hfg j.1 j.2.1 j.2.2) (hfrac j.1 j.2.1 j.2.2)
      (hsm j.1 j.2.1 j.2.2) (hζB j.1 j.2.1 j.2.2) (hgal j.1 j.2.1 j.2.2) (θ j.1 j.2.1 j.2.2)
      (hθ j.1 j.2.1 j.2.2) (hlc j.1 j.2.1 j.2.2)
  choose Γ iG iF iA iS ψ hψe hψc hψs hrest using hch
  refine ⟨Fintype.card J, A2, ⟨hmd, hsep, hvc⟩, hdom, hiso, ULift.{u} (Fin (Fintype.card J)), inferInstance,
    fun i => i.down, fun i => Bsub (eJ.symm i.down), fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun i => Γ (eJ.symm i.down), fun i => iG _, fun i => iF _, fun i => iA _,
    fun i => iS _, fun i => ψ (eJ.symm i.down), fun i => hψe _, fun i => hψc _, ?_, fun i => hrest _⟩
  rintro Rr ⟨i, P, hP, hRr⟩
  obtain ⟨Q, hQ, hQe⟩ := hψs (eJ.symm i) P hP
  exact ⟨ULift.up i, Q, hQ, by rw [hRr]; exact congrArg (localizationSet k (A2 i)) hQe.symm⟩

end Foliation.Curves.GaloisCharts
