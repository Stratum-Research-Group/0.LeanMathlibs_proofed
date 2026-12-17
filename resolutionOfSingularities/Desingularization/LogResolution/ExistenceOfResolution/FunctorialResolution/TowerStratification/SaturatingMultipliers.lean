import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SaturatingMultipliers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.exists_affineOpen_map_eq_of_germ_eq {V : Scheme.{u}} {x : V} {W0 : V.Opens} (hx : x ∈ W0) (f g : Γ(V, W0))
    (h : V.presheaf.germ W0 x hx f = V.presheaf.germ W0 x hx g) :
    ∃ (W : V.affineOpens) (_ : x ∈ W.1) (hle : W.1 ≤ W0),
      V.presheaf.map (homOfLE hle).op f = V.presheaf.map (homOfLE hle).op g := by
  obtain ⟨W', hxW', iU, iV, hfg⟩ := V.presheaf.germ_eq x hx hx f g h
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWW0⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open hxW' W'.2
  have hWW' : W ≤ W' := hWW0
  have hle : (⟨W, hW⟩ : V.affineOpens).1 ≤ W0 := le_trans hWW' iU.le
  refine ⟨⟨W, hW⟩, hxW, hle, ?_⟩
  have e1 : homOfLE hle = homOfLE hWW' ≫ iU := Subsingleton.elim _ _
  have e2 : homOfLE hle = homOfLE hWW' ≫ iV := Subsingleton.elim _ _
  calc V.presheaf.map (homOfLE hle).op f = V.presheaf.map (homOfLE hWW').op (V.presheaf.map iU.op f) := by
        rw [e1, op_comp, Functor.map_comp, CommRingCat.comp_apply]
    _ = V.presheaf.map (homOfLE hWW').op (V.presheaf.map iV.op g) := by rw [hfg]
    _ = V.presheaf.map (homOfLE hle).op g := by
        rw [e2, op_comp, Functor.map_comp, CommRingCat.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.map_homOfLE_map_homOfLE {V : Scheme.{u}} {U W W' : V.Opens} (h1 : W ≤ U) (h2 : W' ≤ W) (f : Γ(V, U)) :
    V.presheaf.map (homOfLE h2).op (V.presheaf.map (homOfLE h1).op f) = V.presheaf.map (homOfLE (h2.trans h1)).op f := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE {V : Scheme.{u}} {x : V} {U W : V.Opens} (h : W ≤ U) (hx : x ∈ W) (f : Γ(V, U)) :
    V.presheaf.germ W x hx (V.presheaf.map (homOfLE h).op f) = V.presheaf.germ U x (h hx) f :=
  V.presheaf.germ_res_apply _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.inStalk_of_hasSaturatingMultiplier {V : Scheme.{u}} (I J : V.IdealSheafData) (t : Γ(V, ⊤))
    (hsat : ∀ (W : V.affineOpens) (g : Γ(V, W.1)),
      g ∈ J.ideal W ↔ ∃ k : ℕ, (V.presheaf.map (homOfLE le_top).op t) ^ k * g ∈ I.ideal W)
    (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasSaturatingMultiplier V I t x e) (i : Fin c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V J x (e i) := by
  obtain ⟨a, ha, k, hk⟩ := h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hk
  obtain ⟨W1, hx1, s, hs, hse⟩ := ha i
  obtain ⟨Ua, hxa, sa, rfl⟩ := V.presheaf.exists_germ_eq a
  obtain ⟨Ub, hxb, sb, rfl⟩ := V.presheaf.exists_germ_eq b
  obtain ⟨Ue, hxe, se, hse'⟩ := V.presheaf.exists_germ_eq (e i)
  have hxA : x ∈ W1.1 ⊓ Ua ⊓ Ub ⊓ Ue := ⟨⟨⟨hx1, hxa⟩, hxb⟩, hxe⟩
  obtain ⟨_, ⟨W0, hW0, rfl⟩, hx0, h0'⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open hxA (W1.1 ⊓ Ua ⊓ Ub ⊓ Ue).2
  have h0 : W0 ≤ W1.1 ⊓ Ua ⊓ Ub ⊓ Ue := h0'
  have h01 : W0 ≤ W1.1 := h0.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have h0a : W0 ≤ Ua := h0.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have h0b : W0 ≤ Ub := h0.trans (inf_le_left.trans inf_le_right)
  have h0e : W0 ≤ Ue := h0.trans inf_le_right
  have eq1 : V.presheaf.germ W0 x hx0 (V.presheaf.map (homOfLE h01).op s) =
      V.presheaf.germ W0 x hx0 (V.presheaf.map (homOfLE h0a).op sa * V.presheaf.map (homOfLE h0e).op se) := by
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, hse, hse']
  obtain ⟨W2, hx2, h20, hW2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.exists_affineOpen_map_eq_of_germ_eq hx0 _ _ eq1
  have eq2 : V.presheaf.germ W2.1 x hx2 ((V.presheaf.map (homOfLE le_top).op t) ^ k) =
      V.presheaf.germ W2.1 x hx2 (V.presheaf.map (homOfLE (h20.trans h0b)).op sb *
        V.presheaf.map (homOfLE (h20.trans h0a)).op sa) := by
    rw [map_pow, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, hb]
  obtain ⟨W, hxW, hW2le, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.exists_affineOpen_map_eq_of_germ_eq hx2 _ _ eq2
  simp only [map_pow, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.map_homOfLE_map_homOfLE] at hW
  have hW2' := congrArg (V.presheaf.map (homOfLE hW2le).op) hW2
  simp only [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.map_homOfLE_map_homOfLE] at hW2'
  have hWW1 : W ≤ W1 := hW2le.trans (h20.trans h01)
  refine ⟨W, hxW, V.presheaf.map (homOfLE (hW2le.trans (h20.trans h0e))).op se, ?_, ?_⟩
  · refine (hsat W _).2 ⟨k, ?_⟩
    have hsW : V.presheaf.map (homOfLE hWW1).op s ∈ I.ideal W := by
      rw [← I.map_ideal hWW1]
      exact Ideal.mem_map_of_mem _ hs
    have e3 : (V.presheaf.map (homOfLE le_top).op t) ^ k *
        V.presheaf.map (homOfLE (hW2le.trans (h20.trans h0e))).op se =
        V.presheaf.map (homOfLE (hW2le.trans (h20.trans h0b))).op sb * V.presheaf.map (homOfLE hWW1).op s := by
      rw [hW, mul_assoc]
      congr 1
      exact hW2'.symm
    rw [e3]
    exact Ideal.mul_mem_left _ _ hsW
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, hse']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SaturatingMultipliers
