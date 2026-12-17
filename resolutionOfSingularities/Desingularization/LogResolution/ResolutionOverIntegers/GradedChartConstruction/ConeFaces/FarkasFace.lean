import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.LinealitySet
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality

def finAppendAddEquiv (n l : ℕ) : ((Fin n → ℤ) × (Fin l → ℤ)) ≃+ (Fin (n + l) → ℤ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd l i), fun j => x (Fin.natAdd n j))
  left_inv p := by ext i <;> simp
  right_inv x := Fin.append_castAdd_natAdd
  map_add' p q := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma mem_closure_iff_finAppendAddEquiv_mem {n l m : ℕ} (g : Fin m → (Fin n → ℤ) × (Fin l → ℤ)) (x : (Fin n → ℤ) × (Fin l → ℤ)) :
    x ∈ AddSubmonoid.closure (Set.range g) ↔
      finAppendAddEquiv n l x ∈ AddSubmonoid.closure (Set.range (fun i => finAppendAddEquiv n l (g i))) := by
  rw [AddSubmonoid.mem_closure_range_iff_of_fintype, AddSubmonoid.mem_closure_range_iff_of_fintype]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul _ _ _
  · rintro ⟨a, ha⟩
    refine ⟨a, (finAppendAddEquiv n l).injective ?_⟩
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality

namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality

theorem farkasFaceMultipleMem : FarkasFaceMultipleMem := by
  intro n l m g w hw
  set e := finAppendAddEquiv n l
  have hmem := mem_closure_iff_finAppendAddEquiv_mem g
  obtain ⟨N, hN, hNw⟩ := exists_nsmul_mem_closure_of_dual_nonneg (fun i => e (g i)) (e w) (by
    intro lam h1 h2 h3
    refine hw (lam.comp e.toAddMonoidHom) (fun q hq => h1 _ ((hmem q).1 hq))
      (fun q hq hnq => h2 _ ((hmem q).1 hq) (by rw [← map_neg]; exact (hmem _).1 hnq))
      (fun q hq hnq => h3 _ ((hmem q).1 hq) (by rw [← map_neg]; exact fun h => hnq ((hmem _).2 h))))
  refine ⟨N, hN, (hmem _).2 ?_⟩
  rw [map_nsmul]
  exact hNw

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
