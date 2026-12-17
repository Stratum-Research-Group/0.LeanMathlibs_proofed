import Foliation.Curves.LocalToGlobal.LocalRingTransport
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial

section Emb

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]
  (ι : K →ₐ[k] E) (Kk : IntermediateField k E)

noncomputable def baseToIntermediate (hKK : ∀ a : K, ι a ∈ Kk) : K →+* Kk :=
  RingHom.codRestrict (ι : K →+* E) Kk hKK

theorem baseToIntermediate_coe (hKK : ∀ a : K, ι a ∈ Kk) (a : K) : ((baseToIntermediate ι Kk hKK a : Kk) : E) = ι a := rfl

theorem isScalarTower_baseToIntermediate (hKK : ∀ a : K, ι a ∈ Kk) :
    @IsScalarTower k K Kk _ (baseToIntermediate ι Kk hKK).toAlgebra.toSMul _ := by
  letI := (baseToIntermediate ι Kk hKK).toAlgebra
  refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
  apply Subtype.ext
  show algebraMap k E c = ι (algebraMap k K c)
  rw [ι.commutes]

theorem adjoin_eq_top_of_generators [Algebra K Kk] (hφ : ∀ a : K, ((algebraMap K Kk a : Kk) : E) = ι a)
    (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x)
    (Kp : IntermediateField Kf E) (hKk : ∀ x : E, x ∈ Kk ↔ x ∈ Kp) (Sset : Set E)
    (hKp : Kp = IntermediateField.adjoin Kf Sset) (T : Set Kk)
    (hT : ∀ s ∈ Sset, ∃ z ∈ IntermediateField.adjoin K T, (z : E) = s) :
    IntermediateField.adjoin K T = ⊤ := by
  set F := IntermediateField.adjoin K T with hF
  let G : IntermediateField Kf E :=
    { carrier := {y | ∃ z ∈ F, (z : E) = y}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, F.mul_mem ha hb, rfl⟩
      one_mem' := ⟨1, F.one_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, F.add_mem ha hb, rfl⟩
      zero_mem' := ⟨0, F.zero_mem, rfl⟩
      algebraMap_mem' := by
        intro x
        obtain ⟨a, ha⟩ := (hKf x).1 x.2
        exact ⟨algebraMap K Kk a, F.algebraMap_mem a, by rw [hφ, ha]; rfl⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, F.inv_mem ha, by simp⟩ }
  have hle : Kp ≤ G := by
    rw [hKp, IntermediateField.adjoin_le_iff]
    intro s hs; exact hT s hs
  rw [eq_top_iff]
  intro z _
  obtain ⟨z', hz', hzz⟩ := hle ((hKk z).1 z.2)
  have : z' = z := Subtype.ext hzz
  rw [← this]; exact hz'

theorem derivation_eq_of_agree_on_base [Algebra K Kk] [CharZero K]
    (hφ : ∀ a : K, ((algebraMap K Kk a : Kk) : E) = ι a)
    (T : Set Kk) (htop : IntermediateField.adjoin K T = ⊤) (halg : ∀ t ∈ T, IsAlgebraic K t)
    (δ : Derivation k Kk Kk) (Dc : Derivation k E E)
    (hδ : ∀ a : K, ((δ (algebraMap K Kk a) : Kk) : E) = Dc (ι a)) :
    ∀ z : Kk, ((δ z : Kk) : E) = Dc (z : E) := by
  let Δ : Derivation k Kk E := (Algebra.linearMap Kk E).compDer δ - Dc.compAlgebraMap Kk
  have hΔ : ∀ z, Δ z = ((δ z : Kk) : E) - Dc (z : E) := fun z => rfl
  have hK : ∀ c : K, Δ (algebraMap K Kk c) = 0 := by
    intro c; rw [hΔ, hδ, hφ, sub_self]
  intro z
  have hz : Δ z = 0 := Algebra.derivation_eq_zero_of_mem_adjoin Δ hK T
    (fun t ht => Algebra.derivation_eq_zero_of_isAlgebraic Δ hK (halg t ht)) z (by rw [htop]; trivial)
  rw [hΔ, sub_eq_zero] at hz; exact hz

theorem eval₂_coe_eq_eval_map [Algebra K Kk] (hφ : ∀ a : K, ((algebraMap K Kk a : Kk) : E) = ι a) (x : Kk) (p : K[X]) :
    ((p.eval₂ (algebraMap K Kk) x : Kk) : E) = (p.map (ι : K →+* E)).eval (x : E) := by
  have hc : (algebraMap Kk E).comp (algebraMap K Kk) = (ι : K →+* E) := RingHom.ext hφ
  rw [eval_map, ← hc]
  exact Polynomial.hom_eval₂ p (algebraMap K Kk) (algebraMap Kk E) x

theorem exists_monic_subalgebra_iff_of_embedding [Algebra K Kk] (hφ : ∀ a : K, ((algebraMap K Kk a : Kk) : E) = ι a)
    (y : Subalgebra k K) (St : Subalgebra k E) (hy : ∀ a, a ∈ y ↔ ι a ∈ St)
    (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x) (x : Kk) :
    (∃ p : K[X], p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K Kk) x = 0) ↔
    (∃ q : E[X], q.Monic ∧ (∀ j, q.coeff j ∈ St ∧ q.coeff j ∈ Kf) ∧ q.eval (x : E) = 0) := by
  constructor
  · rintro ⟨p, hp, hc, h0⟩
    refine ⟨p.map (ι : K →+* E), hp.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact ⟨(hy _).1 (hc j), (hKf _).2 ⟨_, rfl⟩⟩
    · rw [← eval₂_coe_eq_eval_map ι Kk hφ, h0]; rfl
  · rintro ⟨q, hq, hc, h0⟩
    have hl : q ∈ lifts (ι : K →+* E) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      obtain ⟨a, ha⟩ := (hKf _).1 (hc n).2
      exact ⟨a, ha⟩
    obtain ⟨p, hmap, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hl hq
    refine ⟨p, hmon, fun j => (hy _).2 ?_, ?_⟩
    · have := (hc j).1
      rw [← hmap, coeff_map] at this
      exact this
    · apply Subtype.ext
      rw [eval₂_coe_eq_eval_map ι Kk hφ, hmap, h0]; rfl

end Emb

end Foliation.Curves.LocalToGlobal
