# needs the fork with the SQFILL builtin (plain agda fails with NoSuchBuiltinName)
AGDA ?= agda-cubical-uip-dev

generate:
	rm -rf html
	$(AGDA) Everything.agda -i. --html --html-dir=html -vhtml:0
	cp html/Everything.html html/index.html
