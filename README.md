# topos

This is the lean formalization accompanying my Bachelor's thesis "Formalization of the internal language of a topos".
It is a fork of [CharedLee/topos](https://github.com/CharredLee/topos), which itself is a Lean 4 port of content from the Lean 3 topos library at [b-mehta/topos](https://github.com/b-mehta/topos).

## My contributions

This project is structured into three folders

- HelpfulCategoryTheory
    - This folder contains some lemmas and useful categorical constructions
    - All code in this folder is my code.

- NewDefinitions
    - This folder contains the new definitions of subobjects, power objects, topoi etc.
    - It is the main part of this project
    - The following files contain only my code
        - NewClassifierMeet.lean contains the definitions of the logical connectives and some statements about the connective "Classifier.meet", which corresponds to the adjunction
        - NewPowerOperations.lean contains the function turning a connective on the classifier into an operation on power objects
        - NewOverTopos.lean contains a construction of classifiers and power objects in slice categories
        - LocalCartesianClosure.lean defines right adjoint functor to the functor "star X"
    - The other files contain my code and refactored versions of original code from CharredLee/topos
        - NewClassifier.lean contains the new definitionsof subobject classifiers
        - NewPower.lean contains the new definition of power objects.
        - NewTopos.lean contains the new definition of a topos
        - NewTypes.lean contains the construction of a subobject classifier and power objects in the category "Type u"
        - NewExponentials contains the constructions of power objects from exponential objects (my work) and the construction of an instance of CartesianClosed C for some topos C (Charlie Conneen's work)
        - NewColimits.lean contains the proof
    
    OldDefinitions
        - This Folder contains the old definitions of subobject classifiers, power objects and topoi inerited from CharredLee/Topos
        - It contains original code from CharredLee/Topos, as well as some additions from the early stages of my formalization
    


For an even more detailed description of which code is mine and which code comes from CharredLee/Topos, please look at the commit history.