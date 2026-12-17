import Mathlib.FieldTheory.Extension
universe u_1 u_2 u_3

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.FrobeniusLiftField

structure PartialLift (F : Type u_1) (K : Type u_2) (B : Type u_3) [Field F] [Field K] [Algebra F K]
    [CommRing B] [Algebra F B] where
  carrier : IntermediateField F K
  emb : carrier →ₐ[F] B

namespace PartialLift

variable {F : Type u_1} {K : Type u_2} {B : Type u_3} [Field F] [Field K] [Algebra F K]
  [CommRing B] [Algebra F B]

instance instPreorder : Preorder (PartialLift F K B) where
  le L₁ L₂ := ∃ h : L₁.carrier ≤ L₂.carrier,
    ∀ x : L₁.carrier, L₂.emb (IntermediateField.inclusion h x) = L₁.emb x
  le_refl L := ⟨le_rfl, fun _ => rfl⟩
  le_trans := by
    rintro a b c ⟨hab, eab⟩ ⟨hbc, ebc⟩
    refine ⟨hab.trans hbc, fun x => ?_⟩
    rw [← eab x, ← ebc (IntermediateField.inclusion hab x)]
    rfl

def bot : PartialLift F K B :=
  ⟨⊥, (Algebra.ofId F B).comp (IntermediateField.botEquiv F K).toAlgHom⟩

theorem bot_le (L : PartialLift F K B) : bot ≤ L := by
  have hle : (bot : PartialLift F K B).carrier ≤ L.carrier := fun y hy =>
    (_root_.bot_le : (⊥ : IntermediateField F K) ≤ L.carrier) hy
  refine ⟨hle, fun x => ?_⟩
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
    (show (x : K) ∈ (⊥ : IntermediateField F K) from x.2)
  have h1 : IntermediateField.inclusion hle x = algebraMap F L.carrier a := Subtype.ext ha.symm
  have h2 : x = algebraMap F (bot : PartialLift F K B).carrier a := Subtype.ext ha.symm
  rw [h1, AlgHom.commutes, h2, AlgHom.commutes]

theorem isChain_insert_bot (c : Set (PartialLift F K B)) (hc : IsChain (· ≤ ·) c) :
    IsChain (· ≤ ·) (insert bot c) :=
  hc.insert fun b _ _ => Or.inl (bot_le b)

theorem directed_carrier_insert_bot (c : Set (PartialLift F K B)) (hc : IsChain (· ≤ ·) c) :
    Directed (· ≤ ·) (fun i : ↥(insert bot c) => (i.val).carrier) := by
  intro i j
  rcases (isChain_insert_bot c hc).total i.2 j.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨j, h, le_rfl⟩
  · exact ⟨i, le_rfl, h⟩

open IntermediateField in
def iSupChain (c : Set (PartialLift F K B)) (hc : IsChain (· ≤ ·) c) : PartialLift F K B :=
  let t (i : ↑(insert bot c)) := i.val.carrier
  have hc' := isChain_insert_bot c hc
  have dir : Directed (· ≤ ·) t := directed_carrier_insert_bot c hc
  ⟨iSup t, (Subalgebra.iSupLift (toSubalgebra <| t ·) dir (·.val.emb) (fun i j h ↦
    AlgHom.ext fun x ↦ (hc'.total i.2 j.2).elim (fun hij ↦ (hij.snd x).symm) fun hji ↦ by
      rw [AlgHom.comp_apply, ← inclusion]
      dsimp only [coe_type_toSubalgebra]
      rw [← hji.snd (inclusion h x), inclusion_inclusion, inclusion_self, AlgHom.id_apply x])
    _ le_rfl).comp
      (Subalgebra.equivOfEq _ _ <| toSubalgebra_iSup_of_directed dir)⟩

set_option backward.isDefEq.respectTransparency false in
open IntermediateField in
theorem le_iSupChain (c : Set (PartialLift F K B)) (hc : IsChain (· ≤ ·) c) ⦃σ : PartialLift F K B⦄
    (hσ : σ ∈ insert bot c) : σ ≤ iSupChain c hc :=
  let t (i : ↑(insert bot c)) := i.val.carrier
  ⟨le_iSup t ⟨σ, hσ⟩, fun x ↦ by
    dsimp only [iSupChain, AlgHom.comp_apply]
    exact Subalgebra.iSupLift_inclusion (K := (toSubalgebra <| t ·))
      (i := ⟨σ, hσ⟩) x (le_iSup (toSubalgebra <| t ·) ⟨σ, hσ⟩)⟩

theorem exists_mem_of_mem_carrier_iSupChain (c : Set (PartialLift F K B)) (hc : IsChain (· ≤ ·) c) {x : K}
    (hx : x ∈ (iSupChain c hc).carrier) : ∃ σ ∈ insert bot c, x ∈ σ.carrier := by
  have hx' : x ∈ ((⨆ i : ↥(insert bot c), (i.val).carrier : IntermediateField F K) : Set K) := hx
  rw [IntermediateField.coe_iSup_of_directed (directed_carrier_insert_bot c hc), Set.mem_iUnion] at hx'
  obtain ⟨i, hi⟩ := hx'
  exact ⟨i.val, i.2, hi⟩

def IsLift (I : Ideal B) (g : K →+* (B ⧸ I)) (σ : PartialLift F K B) : Prop :=
  ∀ x : σ.carrier, Ideal.Quotient.mk I (σ.emb x) = g x

theorem isLift_iSupChain (I : Ideal B) (g : K →+* (B ⧸ I)) (c : Set (PartialLift F K B))
    (hc : IsChain (· ≤ ·) c) (hgood : ∀ σ ∈ c, IsLift I g σ) (hbot : IsLift I g (bot : PartialLift F K B)) :
    IsLift I g (iSupChain c hc) := by
  intro x
  obtain ⟨σ, hσ, hxσ⟩ := exists_mem_of_mem_carrier_iSupChain c hc x.2
  obtain ⟨hle, he⟩ := le_iSupChain c hc hσ
  have hσg : IsLift I g σ := by
    rcases Set.mem_insert_iff.mp hσ with rfl | h
    · exact hbot
    · exact hgood σ h
  have hx : IntermediateField.inclusion hle ⟨x, hxσ⟩ = x := Subtype.ext rfl
  have e := he ⟨x, hxσ⟩
  rw [hx] at e
  rw [e]
  exact hσg ⟨x, hxσ⟩

theorem exists_ringHom_comp_mk_eq (I : Ideal B) (g : K →+* (B ⧸ I)) (hbot : IsLift I g (bot : PartialLift F K B))
    (hstep : ∀ σ : PartialLift F K B, IsLift I g σ → ∀ b : K, b ∉ σ.carrier →
      ∃ τ : PartialLift F K B, σ ≤ τ ∧ IsLift I g τ ∧ b ∈ τ.carrier) :
    ∃ f : K →+* B, (Ideal.Quotient.mk I).comp f = g := by
  obtain ⟨m, hm⟩ := zorn_le₀ {σ : PartialLift F K B | IsLift I g σ} fun c hcS hc =>
    ⟨iSupChain c hc, isLift_iSupChain I g c hc (fun σ hσ => hcS hσ) hbot,
      fun z hz => le_iSupChain c hc (Set.mem_insert_of_mem _ hz)⟩
  have htop : ∀ x : K, x ∈ m.carrier := by
    intro x
    by_contra hx
    obtain ⟨τ, hmτ, hτ, hxτ⟩ := hstep m hm.prop x hx
    obtain ⟨hle, -⟩ := hm.2 hτ hmτ
    exact hx (hle hxτ)
  let e : K →+* m.carrier :=
    { toFun := fun x => ⟨x, htop x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(m.emb : m.carrier →+* B).comp e, ?_⟩
  ext x
  exact hm.prop ⟨x, htop x⟩

end PartialLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.FrobeniusLiftField
