import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.RegularLocalRing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CotangentIndependence
section

open IsLocalRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.exists_linearIndependent_cotangent_of_regular_quotient {R : Type*} [CommRing R] [IsRegularLocalRing R] (J : Ideal R)
    [IsRegularLocalRing (R ⧸ J)] (c : ℕ) (hc : (c : WithBot ℕ∞) + ringKrullDim (R ⧸ J) ≤ ringKrullDim R) :
    ∃ (g : Fin c → R) (hm : ∀ a, g a ∈ maximalIdeal R), (∀ a, g a ∈ J) ∧
      LinearIndependent (ResidueField R) (fun a => (maximalIdeal R).toCotangent ⟨g a, hm a⟩) := by
  classical
  set m := maximalIdeal R with hm_def
  set K := ResidueField R
  set V := CotangentSpace R
  have hJm : J ≤ m := IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  set X : Set V := {v | ∃ x : m, (x : R) ∈ J ∧ m.toCotangent x = v} with hX
  obtain ⟨b, hbX, hbspan, hbli⟩ := exists_linearIndependent K X
  have hbfin : b.Finite := LinearIndependent.setFinite hbli
  choose lift hlift using m.toCotangent_surjective
  have hXc : ∀ v ∈ X, ∃ x : m, (x : R) ∈ J ∧ m.toCotangent x = v := fun v hv => hv
  let gb : V → m := fun v => if h : v ∈ X then Classical.choose (hXc v h) else lift v
  have hgbJ : ∀ v ∈ b, ((gb v : m) : R) ∈ J := by
    intro v hv
    have h := hbX hv
    simp only [gb, dif_pos h]
    exact (Classical.choose_spec (hXc v h)).1
  have hgbC : ∀ v ∈ b, m.toCotangent (gb v) = v := by
    intro v hv
    have h := hbX hv
    simp only [gb, dif_pos h]
    exact (Classical.choose_spec (hXc v h)).2
  have hmap : m.map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨s, hscard, hsspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal (R ⧸ J)))
  choose zl hzl using (Ideal.Quotient.mk_surjective (I := J))
  have hzlm : ∀ y ∈ maximalIdeal (R ⧸ J), zl y ∈ m := by
    intro y hy
    by_contra h
    have hu : IsUnit (zl y) := IsLocalRing.notMem_maximalIdeal.mp h
    have hu' := hu.map (Ideal.Quotient.mk J)
    rw [hzl] at hu'
    exact (IsLocalRing.mem_maximalIdeal _).mp hy hu'
  have hsm : ∀ y ∈ s, y ∈ maximalIdeal (R ⧸ J) := fun y hy => hsspan ▸ Submodule.subset_span hy
  let zt : R ⧸ J → V := fun y => if h : y ∈ maximalIdeal (R ⧸ J) then m.toCotangent ⟨zl y, hzlm y h⟩ else 0
  have hzt : ∀ (y : R ⧸ J) (hy : y ∈ s), zt y = m.toCotangent ⟨zl y, hzlm y (hsm y hy)⟩ := by
    intro y hy; simp only [zt, dif_pos (hsm y hy)]
  have htop : (⊤ : Submodule K V) ≤ Submodule.span K (zt '' (s : Set (R ⧸ J))) ⊔ Submodule.span K b := by
    intro v _
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective v
    have hx : Ideal.Quotient.mk J x ∈ Submodule.span (R ⧸ J) (s : Set (R ⧸ J)) := by
      rw [hsspan, ← hmap]; exact Ideal.mem_map_of_mem _ x.2
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hx
    have hmem : ∀ y ∈ s, zl (f y) * zl y ∈ m := fun y hy => m.mul_mem_left _ (hzlm y (hsm y hy))
    set w : R := (x : R) - ∑ y ∈ s, zl (f y) * zl y with hw
    have hwm : w ∈ m := m.sub_mem x.2 (m.sum_mem hmem)
    have hwJ : w ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hw, map_sub, map_sum]
      simp only [map_mul, hzl, smul_eq_mul] at hf ⊢
      rw [hf, sub_self]
    have hxsplit : x = ⟨w, hwm⟩ + ∑ y ∈ s.attach, zl (f y) • (⟨zl y, hzlm y (hsm y y.2)⟩ : m) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, hw]
      rw [Finset.sum_attach s (fun y => zl (f y) * zl y)]
      ring
    rw [hxsplit, map_add, map_sum]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.sum_mem _ fun y _ => ?_)
    · have hv : m.toCotangent ⟨w, hwm⟩ ∈ Submodule.span K X := Submodule.subset_span ⟨⟨w, hwm⟩, hwJ, rfl⟩
      rwa [← hbspan] at hv
    · rw [map_smul]
      refine Submodule.mem_sup_left (Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ?_))
      exact ⟨y, y.2, hzt y y.2⟩
  have hbF : Fintype b := hbfin.fintype
  have hfinV : Module.finrank K V ≤ s.card + b.ncard := by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top] at h1
    refine h1.trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_))
    · have := finrank_span_finset_le_card (R := K) (s.image zt)
      rw [Finset.coe_image] at this
      exact this.trans Finset.card_image_le
    · rw [Set.ncard_eq_toFinset_card']; exact finrank_span_le_card (b : Set V)
  have hdimR : ringKrullDim R = (Module.finrank K V : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  have hdimQ : ringKrullDim (R ⧸ J) = ((maximalIdeal (R ⧸ J)).spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  rw [hdimR, hdimQ, ← hscard] at hc
  have hc' : c + s.card ≤ Module.finrank K V := by exact_mod_cast hc
  have hcb : c ≤ Nat.card b := by rw [Nat.card_coe_set_eq]; omega
  have := hbfin.to_subtype
  let e := Finite.equivFin b
  let emb : Fin c → b := fun a => e.symm (Fin.castLE hcb a)
  have hemb : Function.Injective emb := e.symm.injective.comp (Fin.castLE_injective hcb)
  refine ⟨fun a => ((gb (emb a) : m) : R), fun a => (gb (emb a)).2, fun a => hgbJ _ (emb a).2, ?_⟩
  have hfun : (fun a => m.toCotangent ⟨((gb (emb a) : m) : R), (gb (emb a)).2⟩) = ((↑) : b → V) ∘ emb := by
    funext a
    simp only [Subtype.coe_eta, Function.comp]
    exact hgbC _ (emb a).2
  rw [hfun]
  exact hbli.comp emb hemb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CotangentIndependence
