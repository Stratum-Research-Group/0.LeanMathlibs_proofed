import Foliation.Curves.LocalToGlobal.StrictHenselianSetting
import Foliation.Curves.LocalToGlobal.CoordinateDerivationsPreserveTower

open Polynomial

universe u

namespace Foliation.Curves.LocalToGlobal.HenselisationDerivation

open LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def derivationStableSubalgebra (H : Subalgebra k E) (W : Derivation k E E) : Subalgebra k E where
  carrier := {h | h ∈ H ∧ W h ∈ H}
  mul_mem' := by
    rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact H.add_mem (H.mul_mem ha hWb) (H.mul_mem hb hWa)
  add_mem' := by
    rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
    exact ⟨H.add_mem ha hb, by rw [_root_.map_add]; exact H.add_mem hWa hWb⟩
  algebraMap_mem' := fun c => ⟨H.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact H.zero_mem⟩

theorem derivation_mem_of_isHenselizationAt {S H : Subalgebra k E} {P : Set E} (hH : IsHenselizationAt S H P) (W : Derivation k E E)
    (hW : ∀ s ∈ S, W s ∈ H) : ∀ h ∈ H, W h ∈ H := by
  obtain ⟨hSH, ⟨inst, hmax⟩, huniv⟩ := hH
  have : IsLocalRing H := inst.toIsLocalRing
  have hunitH : ∀ a : H, IsUnit a ↔ (a : E) ∉ P := by
    intro a; rw [← hmax a, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  set H1 := derivationStableSubalgebra H W with hH1def
  have hH1H : H1 ≤ H := fun h hh => hh.1
  have hunit1 : ∀ a : H1, IsUnit a ↔ (a : E) ∉ P := by
    intro a
    constructor
    · intro hu
      exact (hunitH _).1 (hu.map (Subalgebra.inclusion hH1H))
    · intro hp
      obtain ⟨u, hu⟩ := (hunitH ⟨a, a.2.1⟩).2 hp
      have hab : (a : E) * (((u⁻¹ : Hˣ) : H) : E) = 1 := by
        have := u.mul_inv; rw [hu] at this; exact congrArg Subtype.val this
      have hbH : (((u⁻¹ : Hˣ) : H) : E) ∈ H := (((u⁻¹ : Hˣ) : H)).2
      have ha0 : (a : E) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact zero_ne_one hab
      have hb : (((u⁻¹ : Hˣ) : H) : E) = (a : E)⁻¹ := eq_inv_of_mul_eq_one_right hab
      have hWb : W (((u⁻¹ : Hˣ) : H) : E) ∈ H := by
        rw [hb, Derivation.leibniz_inv, smul_eq_mul]
        rw [hb] at hbH
        exact H.mul_mem (H.neg_mem (pow_mem hbH 2)) a.2.2
      have hab' : a * (⟨_, hbH, hWb⟩ : H1) = 1 := Subtype.ext hab
      exact ⟨⟨a, ⟨_, hbH, hWb⟩, hab', by rw [mul_comm]; exact hab'⟩, rfl⟩
  have hPadd : ∀ a b : E, a ∈ H → b ∈ H → a ∈ P → b ∈ P → a + b ∈ P := by
    intro a b ha hb hpa hpb
    have h1 := (hmax ⟨a, ha⟩).2 hpa
    have h2 := (hmax ⟨b, hb⟩).2 hpb
    exact (hmax (⟨a, ha⟩ + ⟨b, hb⟩)).1 (add_mem h1 h2)
  have hnt : Nontrivial H1 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hloc : IsLocalRing H1 := by
    refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
    rw [mem_nonunits_iff, hunit1, not_not] at ha hb ⊢
    exact hPadd _ _ a.2.1 b.2.1 ha hb
  have hmem1 : ∀ a : H1, a ∈ IsLocalRing.maximalIdeal H1 ↔ (a : E) ∈ P := by
    intro a; rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit1, not_not]
  let ι : H1 →ₐ[k] H := Subalgebra.inclusion hH1H
  have hι : ∀ a : H1, ((ι a : H) : E) = (a : E) := fun _ => rfl
  have hhens : HenselianLocalRing H1 := by
    refine { toIsLocalRing := hloc, is_henselian := ?_ }
    intro f hf a₀ h1 h2
    set g : H[X] := f.map (ι : H1 →+* H) with hg
    have hgm : g.Monic := hf.map _
    have hge : ∀ x : H1, g.eval (ι x) = ι (f.eval x) := fun x => by
      rw [hg, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (ι : H1 →+* H) x
    have hgd : ∀ x : H1, g.derivative.eval (ι x) = ι (f.derivative.eval x) := fun x => by
      rw [hg, Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (ι : H1 →+* H) x
    have h1' : g.eval (ι a₀) ∈ IsLocalRing.maximalIdeal H := by
      rw [hge]; exact (hmax _).2 ((hmem1 _).1 h1)
    have h2' : IsUnit (g.derivative.eval (ι a₀)) := by rw [hgd]; exact h2.map ι
    obtain ⟨a, ha, hda⟩ := HenselianLocalRing.is_henselian g hgm (ι a₀) h1' h2'

    have hua : IsUnit (g.derivative.eval a) := by
      by_contra hnu
      have hm : g.derivative.eval a ∈ IsLocalRing.maximalIdeal H :=
        (IsLocalRing.mem_maximalIdeal _).2 hnu
      have hdv : g.derivative.eval a - g.derivative.eval (ι a₀) ∈ IsLocalRing.maximalIdeal H := by
        obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub a (ι a₀) g.derivative
        rw [hc]; exact Ideal.mul_mem_right _ _ hda
      have : g.derivative.eval (ι a₀) ∈ IsLocalRing.maximalIdeal H := by
        have := sub_mem hm hdv; simpa using this
      exact ((IsLocalRing.mem_maximalIdeal _).1 this) h2'
    obtain ⟨v, hv⟩ := hua

    set G : E[X] := g.map H.val.toRingHom with hG
    have hGe : G.eval (a : E) = ((g.eval a : H) : E) := by
      rw [hG, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply H.val.toRingHom a
    have hGd : G.derivative.eval (a : E) = ((g.derivative.eval a : H) : E) := by
      rw [hG, Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply H.val.toRingHom a
    have hGc : ∀ i, W (G.coeff i) ∈ H := by
      intro i
      rw [hG, Polynomial.coeff_map, hg, Polynomial.coeff_map]
      exact (f.coeff i).2.2
    have hfor := CoordinateDerivation.derivation_eval_polynomial W G (a : E)
    rw [hGe, show g.eval a = 0 from ha, hGd] at hfor
    simp only [ZeroMemClass.coe_zero, _root_.map_zero] at hfor
    have hvv : ((g.derivative.eval a : H) : E) * (((v⁻¹ : Hˣ) : H) : E) = 1 := by
      rw [← hv]; exact congrArg Subtype.val v.mul_inv
    have hWa : W (a : E) = -(∑ i ∈ Finset.range (G.natDegree + 1), W (G.coeff i) * (a : E) ^ i) *
        (((v⁻¹ : Hˣ) : H) : E) := by
      linear_combination (-(((v⁻¹ : Hˣ) : H) : E)) * hfor - W (a : E) * hvv
    have hWaH : W (a : E) ∈ H := by
      rw [hWa]
      exact H.mul_mem (H.neg_mem (sum_mem fun i _ => H.mul_mem (hGc i) (pow_mem a.2 i)))
        (((v⁻¹ : Hˣ) : H)).2
    refine ⟨⟨a, a.2, hWaH⟩, ?_, ?_⟩
    · have hinj : Function.Injective ι := Subalgebra.inclusion_injective hH1H
      apply hinj
      rw [← hge, _root_.map_zero]
      exact ha
    · rw [hmem1]
      exact (hmax _).1 hda

  have hSH1 : S ≤ H1 := fun s hs => ⟨hSH hs, hW s hs⟩
  let φ : S →ₐ[k] H1 := Subalgebra.inclusion hSH1
  obtain ⟨ψ, ⟨hψl, hψe⟩, -⟩ := huniv H1 φ (fun s => ⟨fun hs => (hmem1 _).2 hs,
    fun hs => (hunit1 _).2 hs⟩)
  let φ' : S →ₐ[k] H := Subalgebra.inclusion hSH
  obtain ⟨χ, -, huniq⟩ := huniv H φ' (fun s => ⟨fun hs => (hmax _).2 hs, fun hs => (hunitH _).2 hs⟩)
  have hid : AlgHom.id k H = χ := huniq _ ⟨fun h hh => (hmax _).2 hh, fun s h hsh => Subtype.ext hsh.symm⟩
  have hcomp : ι.comp ψ = χ := huniq _ ⟨fun h hh => (hmax _).2 ((hmem1 _).1 (hψl h hh)),
    fun s h hsh => by
      show ι (ψ h) = φ' s
      rw [hψe s h hsh]; rfl⟩
  intro h hh
  have := congrArg (fun χ' : H →ₐ[k] H => ((χ' ⟨h, hh⟩ : H) : E)) (hcomp.trans hid.symm)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  exact (ψ ⟨h, hh⟩).2.2

end Foliation.Curves.LocalToGlobal.HenselisationDerivation
