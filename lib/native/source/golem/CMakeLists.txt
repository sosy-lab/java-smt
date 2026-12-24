#
# This file is part of JavaSMT,
# an API wrapper for a collection of SMT solvers:
# https://github.com/sosy-lab/java-smt
#
# SPDX-FileCopyrightText: 2026 Dirk Beyer <https://www.sosy-lab.org>
#
# SPDX-License-Identifier: Apache-2.0
#
cmake_minimum_required(VERSION 3.16)
project(golem_jni CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)

set(GOLEM_BUILD_TEST OFF CACHE BOOL "" FORCE)
set(GOLEM_SRC "" CACHE PATH "Golem checkout")

find_package(JNI REQUIRED)

add_subdirectory(${GOLEM_SRC} golem EXCLUDE_FROM_ALL)

add_library(golemjni SHARED
    ${GOLEM_SRC}/src/bin/golem.cpp
    ${CMAKE_CURRENT_SOURCE_DIR}/golem_wrap.cpp)

set_target_properties(golemjni PROPERTIES LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")

target_include_directories(golemjni PRIVATE
    ${JNI_INCLUDE_DIRS}
    ${CMAKE_BINARY_DIR}/_deps/opensmt-src)

target_include_directories(golem_lib PUBLIC
    ${GOLEM_SRC}/src
    ${GOLEM_SRC}/src/include)

target_link_libraries(golemjni PRIVATE golem_lib)
